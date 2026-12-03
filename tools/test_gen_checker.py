#!/usr/bin/env python3
"""Regression tests for tools/gen_checker.py --check.

The generated Checker.v is a trusted-prefix artifact.  The grader relies on
its `Module Checked` ascription: of the example's own
[Proof.strong_universal] to [Equivalence.SPEC] in the SPEC form, and of
its SPEC_ON theorem to [Equivalence.SPEC_ON] under the bound hypothesis in
the SPEC_ON form, which only the examples in gen_checker.SPEC_ON may take.
The build stays green if a part silently ascribes something else (the
omni theorem alone, a theorem from a different module, or nothing at all)
-- nothing Requires a Checker.v.  So --check pins that text, and this file
shows each way the pin can be broken is refused with the right name, and
that the real tree and the real parts are accepted, or the refusals prove
nothing.

Cases: the parts as shipped (accepted, for every example dune generates,
in both forms); the legacy `Module Checked` dropped; [strong_universal]
wired to the omni theorem instead of [Proof.strong_universal]; ascribed
to OMNI_SPEC instead of SPEC; the `<strong_universal>` audit block
dropped; the audit block printing the omni theorem; the omni ascription
placed before the legacy one (a G2 row); a stamped name that is not the
example's; the pinned text present but dead -- the ascription inside a
comment with an unascribed `Module Checked` beside it, a second
`Module Checked` brought in by `Import`, a lookalike audit block with the
real one commented out, a local module chain shadowing the
fully-qualified theorem, a Require line dropped, an `Admitted` (a G2
row), a `Parameter`, a `"` inside a comment that keeps it open across the
`*)` before the ascription, `Module Import` and same-line `Import` shadows
whose inner `Module  Checked` dodges a literal count; a second
`Checked.strong_universal` alias, in the SPEC form and in each SPEC_ON
example (a G2 row); an example with a Proof.v but no Checker.v rule (also
when the rule is only inside a `;` comment); a rule for an example with no
Proof.v; a dune with no rule at all; and the command line itself exiting
1 on a broken part and 0 on the real tree.

The SPEC_ON form and the review findings of
theorem-labs/rocq-linux-process-semantics#153 (the review:
dispatch://OSSV-811/artifact/thermo-pair-bafab37b-md), rows G1 to G6, G8
and G9: SPEC_ON or INPUT_HYP outside the allowlist, in the code and in a
SPEC example's string literal alike; the SPEC_ON witness, hypothesis or
theorem rewired; its hypothesis text not printed; a SPEC_ON Proof.v
without the pinned hypothesis, the witness or the theorem, or with a `"`
in a comment (one refusal, naming the quote).  The binding: `Module Hyp`
holds the entry's checker_text and `hyp_restated`, proved by
reflexivity, and a Checker without either is refused; checker_text is
proof_text with the model names absolute.  One census: each rule is
refused in both forms with one fixed text, and a string literal holding
a word of each rule that counts names, declarations or keywords is
refused as well, in either form.  The pins: a part edited through its
form record, apart from its pin, is refused; with the parts as committed
each form's pins are found in what render prints (the rows under "the
real thing is accepted", where a SPEC pin with a slot other than {name}
stops the run with a KeyError); and G1 holds each SPEC_ON part pin's
slots to name, hyp and checker_text, so that none reads SPEC_ON_THEOREM
or WITNESS_SUFFIX.  The trusted names: every qualified name in the code
starts with one of LIBRARY_PREFIXES (the equivalence definition, the
model, the example's own images and Proof) or with one of the form's own
modules (a component left out, another example's Proof, another library
of the tree and a name of Stdlib, which the Checker requires, are
refused by name), and each trusted name written partly qualified, or
unqualified, is refused by name.  The rows of Paths A and B hold, in
both forms, that no rule reads string-stripped text.  Path A puts code
between two `|"` tokens of a user notation, which Rocq lexes as code
and a string regex cuts out: a shadowing `Module Checked` brought in by
Import (A1), and `Module SourceWf` ascribed partly qualified (A2).  Path
B holds the pinned ascription in a string literal ahead of an unsealed
`Module Checked`.  Path C puts a trusted name, partly qualified, between
the `|(*` and `*)|` tokens of a user notation, which Rocq lexes as code
and the comment stripper cuts out.  Each is refused.
Paths A and C each need a notation, so one census rule refuses every
command that adds a token to Rocq's lexer, in both forms: Notation,
Infix, both Reserved, Tactic Notation and Ltac2 Notation, and a Local,
Global or #[local] one; a Notation command inside a comment is refused
too, and one whose word a comment splits is refused by the allowlist,
since Rocq reads it as two words.  The lexer rows hold the places where
--check's reading of the text and Rocq's could still differ: an Import
inside a nested comment is accepted and one after it refused, `(*`
inside a string gets the quote refusal when the string's closing `"`
falls inside the stripper's comment, and an Import after `*)` inside a
string, outside any comment, is refused.  The allowlist rows hold that
the census is an allowlist of the sentences the two forms emit
(gen_checker.SENTENCE_SHAPES), so that in both forms a command no other
rule names is refused (Include, Export, Open Scope, Ltac, Hint,
Coercion, Canonical Structure, Set Implicit Arguments, a #[local] or
Local Definition, a Module Type, Print Module, a module defined by
`:=`), and so is a command whose words a comment splits
(`Module(**)Shadow` with `Import(**)Shadow`, `Print(**)Assumptions`,
`idtac(**)"<tag>"`), a comment being a token break to Rocq; that an
audit tag spelled `idtac  "<tag>".` or `idtac "<tag>" .` counts as the
tag; that an `ltac:(...)` term, whose idtac prints past the tag count,
is refused; and (G10) that every shape fullmatches a sentence of the
renders.

The whole-code pin: check_text requires each Checker's code to equal its
form's pinned_code, so its rows refuse, in each form, an audit block's
Print Assumptions moved ahead of its tag, `Module SourceWf` ascribed to a
module type of Proof.v, the OmniChecked body bound to another proof (SPEC
form), each Set Printing line dropped and a `Definition nth` above the
first module, and refuse U+00A0 before an absolute name or before
`Checked.strong_universal` as a character outside printable ASCII; the
allowlist's control row, `Definition x := I.`, is refused by the pin; a
row holds each pin's string literals to the form's audit tags; the
acceptance rows hold each whole-code pin's slots, as they hold the SPEC
pins' (check_text formats a whole-code pin with name and, in the SPEC_ON
form, hyp alone, so a pin with another slot stops the run with a
KeyError); and G1 refuses a SPEC_ON hyp that does not match IDENT.
"""

import dataclasses
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import gen_checker  # noqa: E402

EXAMPLES = os.path.join(ROOT, "theories", "Examples")

failures = []


def expect(cond, what):
    if not cond:
        failures.append(what)
        print("FAIL: %s" % what)
    else:
        print("ok:   %s" % what)


def mutate(text, old, new, count=1):
    assert text.count(old) == count, (old, text.count(old))
    return text.replace(old, new)


def refused(text, name, needle, what):
    problems = gen_checker.check_text(text, name)
    expect(problems and all(name in p for p in problems)
           and any(needle in p for p in problems),
           "%s -> refused naming %r (got %r)" % (what, needle, problems))


# --- helpers of rows G1 to G9 ------------------------------------------------
# A new row checks each anchor and each name it reads before it mutates: a
# miss is one FAIL line and the row goes on, so a run against a generator
# that lacks them reports every red row instead of stopping at the first.
ASCRIPTION_NEEDLE = "the pinned ascription is missing or altered"
AUDIT_NEEDLE = "the pinned audit is missing or altered"
PREFIX_NEEDLE = "starts with none of"
SENTENCE_NEEDLE = "holds a sentence the two forms do not emit"
PIN_NEEDLE = "the code differs from its form's pinned code"
CHARACTER_NEEDLE = "a character outside printable ASCII"
HYP_NEEDLE = "its SPEC_ON entry's hyp is not an ASCII identifier-shaped word"
# The absolute prefixes a qualified name of a Checker's code may start
# with, besides the form's own modules: the equivalence definition, the
# model, and the example's own images and Proof ({name}).  Written here a
# second time, apart from gen_checker.LIBRARY_PREFIXES.
LIBRARY_PREFIXES = ("LinuxProcessSemantics.EquivalenceDefinition.",
                    "LinuxProcessSemantics.LinuxProcessSem.",
                    "LinuxProcessSemantics.Examples.{name}.")
MODEL_PREFIX = "LinuxProcessSemantics.LinuxProcessSem."
QUALIFIED = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+")


def replaced(text, old, new, what, count=1):
    """TEXT with OLD replaced by NEW; None, after a FAIL naming WHAT, when
    OLD does not occur COUNT times."""
    found = text.count(old)
    if found != count:
        expect(False, "%s: the anchor %r occurs %d time(s) (found %d)"
               % (what, old, count, found))
        return None
    return text.replace(old, new)


def token_replaced(text, old, new, what):
    """TEXT with its first whole token OLD replaced by NEW, so that
    `...SourceMemImage.Source` is not found inside
    `...SourceMemImage.Source.phdrs`; None, after a FAIL naming WHAT, when
    TEXT holds no such token."""
    m = re.search(r"(?<![\w'.])%s(?![\w']|\.[A-Za-z_])" % re.escape(old),
                  text)
    if m is None:
        expect(False, "%s: the rendering holds the token %r" % (what, old))
        return None
    return text[:m.start()] + new + text[m.end():]


def census_refuses(text, name, needle, what):
    """check_text refuses TEXT, every problem starts with `NAME: `, and one
    problem holds NEEDLE (a string, or a tuple of strings one problem holds
    together).  TEXT None is an anchor miss, already a FAIL."""
    if text is None:
        return
    needles = (needle,) if isinstance(needle, str) else needle
    problems = gen_checker.check_text(text, name)
    expect(problems and all(p.startswith(name + ": ") for p in problems)
           and any(all(n in p for n in needles) for p in problems),
           "%s -> refused naming %r (got %r)" % (what, needle, problems))


def spec_on_field(name, field, what):
    """The text field FIELD of SPEC_ON[NAME]; None, after a FAIL naming
    WHAT, when the entry has no such field."""
    value = getattr(gen_checker.SPEC_ON.get(name), field, None)
    if not isinstance(value, str):
        expect(False, "%s: SPEC_ON[%r] has the text field %r"
               % (what, name, field))
        return None
    return value


def form_record(key, what):
    """gen_checker.FORMS[KEY], a dataclass record; None, after a FAIL naming
    WHAT, when there is none."""
    record = getattr(gen_checker, "FORMS", {}).get(key)
    if not dataclasses.is_dataclass(record):
        expect(False, "%s: gen_checker.FORMS[%r] is a dataclass record"
               % (what, key))
        return None
    return record


# --- the real thing is accepted ---------------------------------------------
names = gen_checker.generated_names(EXAMPLES)
# theories/Examples/dune has a Checker.v rule for each ported example.
expect(len(names) >= 13, "dune generates a Checker.v for %d examples"
       % len(names))
for name in names:
    expect(gen_checker.check_text(gen_checker.render(name), name) == [],
           "rendered Checker.v for %s accepted" % name)
expect(gen_checker.check_examples(EXAMPLES) == [],
       "the examples tree as checked in is accepted")

# --- SPEC_ON: the allowlist, the witness, and refusal elsewhere ----------------
EQUIVALENCE = "LinuxProcessSemantics.EquivalenceDefinition.Equivalence."
on = sorted(gen_checker.SPEC_ON)[0]
on_hyp = gen_checker.SPEC_ON[on].hyp
on_good = gen_checker.render(on)
expect(gen_checker.check_text(on_good, on) == [],
       "rendered SPEC_ON Checker.v for %s accepted" % on)
expect("Module Checked <: %sSPEC_ON Hyp " % EQUIVALENCE in on_good
       and "Module OmniChecked" not in on_good,
       "an allowlisted example ascribes SPEC_ON, not SPEC/OMNI_SPEC")
expect(gen_checker.indent_comment(gen_checker.SPEC_ON[on].proof_text) in on_good,
       "the SPEC_ON Checker.v prints the hypothesis's text")
ON_ALTERED = "the SPEC_ON ascription"
refused(mutate(on_good, "  Definition hyp_witness := "
               "LinuxProcessSemantics.Examples.%s.Proof.%s_witness.\n" % (on, on_hyp), ""),
        on, ON_ALTERED, "SPEC_ON witness dropped")
refused(mutate(on_good, ".Proof.%s.\n  Definition hyp_witness" % on_hyp,
               ".Proof.other_hyp.\n  Definition hyp_witness"),
        on, ON_ALTERED, "SPEC_ON hypothesis renamed")
refused(mutate(on_good, "Proof.%s.\nEnd Checked." % gen_checker.SPEC_ON_THEOREM,
               "Proof.strong_universal.\nEnd Checked."),
        on, ON_ALTERED, "SPEC_ON wired to another theorem")
refused(on_good.replace(gen_checker.indent_comment(gen_checker.SPEC_ON[on].proof_text),
                        "    (hypothesis text omitted)"),
        on, "not printed", "SPEC_ON hypothesis text not printed")
expect(gen_checker.SPEC_ON_WORD.search(gen_checker.render(names[0])) is None,
       "a SPEC example's rendered Checker.v never names SPEC_ON")
plain = names[0]
plain_good = gen_checker.render(plain)
SPEC_ON_ONLY = "only the examples in gen_checker.SPEC_ON may"
refused(mutate(plain_good, "Module Checked <: %sSPEC " % EQUIVALENCE,
               "Module Checked <: %sSPEC_ON Hyp " % EQUIVALENCE),
        plain, SPEC_ON_ONLY, "SPEC_ON outside the allowlist")
refused(plain_good.replace("Module Checked <:",
                           "Module Hyp <: %sINPUT_HYP.\nEnd Hyp.\nModule Checked <:"
                           % EQUIVALENCE, 1),
        plain, SPEC_ON_ONLY, "INPUT_HYP outside the allowlist")
# The SPEC_ON word rule, like every rule but the hypothesis-print rule,
# reads the comment-stripped text with its string literals kept (the rows
# of Paths A and B, under G4, say why): the word is refused in the code
# and inside a string literal alike.
refused(mutate(plain_good, "Section __.\n",
               "Definition SPEC_ON := I.\nSection __.\n"),
        plain, SPEC_ON_ONLY, "SPEC_ON defined in a SPEC example's code")
refused(mutate(plain_good, "Section __.\n",
               'Check "SPEC_ON"%string.\nSection __.\n'),
        plain, SPEC_ON_ONLY,
        "SPEC_ON inside a string literal of a SPEC example's code")
# The census's counts of names, declarations and keywords read the string
# literals too: a string holding a word of each of those rules is refused
# in either form by each of those rules, one row per rule, so that a rule
# that cut the strings out again would miss its word and fail its row.
# The allowlist refuses the string's pieces as well, since it splits inside
# strings; these rows name each counting rule's own text.
CENSUS_WORDS = ('Check "Module Shadow. Module Checked. Require Equivalence. '
                'Load Shadow. Import Checked. Admitted. Print Assumptions I. '
                'Checked.strong_universal"%string.\n')
CENSUS_WORD_RULES = (
    ("`Module Checked`", "`Module Checked` must occur exactly once"),
    ("`Checked.strong_universal`",
     "`Checked.strong_universal` must occur exactly once"),
    ("`Import`", "contains an Import/Export"),
    ("`Load`", "contains a Load/Declare"),
    ("`Admitted`",
     "contains an Admitted/Axiom/Parameter/Hypothesis/Variable/Conjecture/"
     "admit"),
    ("`Print Assumptions`", "exactly two Print Assumptions are allowed"),
    ("`Module Shadow`", "declares modules"),
    ("`Require`", "must hold exactly the five pinned Require lines"))
for ex, ex_good in ((plain, plain_good), (on, on_good)):
    for word, needle in CENSUS_WORD_RULES:
        census_refuses(
            mutate(ex_good, "Section __.\n", CENSUS_WORDS + "Section __.\n"),
            ex, needle, "%s: a string literal holding %s among a word of each "
            "census rule" % (ex, word))
tmp_on = tempfile.mkdtemp(prefix="gen_checker_on_")
try:
    os.makedirs(os.path.join(tmp_on, on))
    proof_path = os.path.join(tmp_on, on, "Proof.v")
    full = (gen_checker.SPEC_ON[on].proof_text + "\n\nLemma %s_witness : True.\nProof. exact I. Qed.\n"
            "Theorem %s : True.\nProof. exact I. Qed.\n"
            % (on_hyp, gen_checker.SPEC_ON_THEOREM))
    def on_problems(text):
        with open(proof_path, "w") as f:
            f.write(text)
        return [p for p in gen_checker.check_spec_on(tmp_on) if p.startswith(on + ":")]
    expect(on_problems(full) == [],
           "a Proof.v with the pinned hypothesis, its witness and the theorem is accepted")
    expect(any("no witness" in p for p in on_problems(
               full.replace("Lemma %s_witness" % on_hyp, "Lemma other_lemma"))),
           "a Proof.v without the witness is refused")
    expect(any("verbatim" in p for p in on_problems(
               mutate(full, "| Fs.ROutside => False", "| Fs.ROutside => True"))),
           "a Proof.v whose hypothesis differs from the pinned text is refused")
    expect(any("does not prove" in p for p in on_problems(
               full.replace("Theorem %s" % gen_checker.SPEC_ON_THEOREM, "Theorem other"))),
           "a Proof.v without the SPEC_ON theorem is refused")
finally:
    shutil.rmtree(tmp_on)

# --- each break of the trusted prefix is refused -----------------------------
name = names[0]
good = gen_checker.render(name)
legacy = gen_checker.LEGACY_ASCRIPTION.format(name=name)
LEGACY_ALTERED = ASCRIPTION_NEEDLE
CHECKED_SPEC = "Module Checked <: %sSPEC" % EQUIVALENCE

refused(mutate(good, legacy, ""), name, LEGACY_ALTERED,
        "legacy `Module Checked` dropped")
refused(mutate(good, ".Proof.strong_universal.\nEnd Checked.",
               ".Proof.omni_strong_universal.\nEnd Checked."),
        name, LEGACY_ALTERED,
        "strong_universal wired to the omni theorem")
refused(mutate(good, CHECKED_SPEC,
               "Module Checked <: LinuxProcessSemantics.EquivalenceDefinition."
               "OmniEquivalence.OMNI_SPEC"),
        name, LEGACY_ALTERED, "Checked ascribed to OMNI_SPEC")
refused(mutate(good, gen_checker.LEGACY_AUDIT, ""), name,
        "Print Assumptions", "<strong_universal> audit block dropped")
refused(mutate(good, "  Print Assumptions Checked.strong_universal.\n",
               "  Print Assumptions OmniChecked.omni_strong_universal.\n"),
        name, "Print Assumptions", "audit block prints the omni theorem")
census_refuses(mutate(good, gen_checker.OMNI_ASCRIPTION_HEAD.format(name=name), ""),
               name, ("the omni ascription", "is missing"), "omni ascription dropped")
refused(good, "other_example", LEGACY_ALTERED,
        "stamped with a name that is not the example's")

# --- the pinned text present but dead --------------------------------------
refused(mutate(good, legacy,
               "(* " + legacy + " *)\nModule Checked.\n"
               "  Definition strong_universal := I.\nEnd Checked.\n"),
        name, LEGACY_ALTERED,
        "ascription commented out, unascribed Module Checked beside it")
refused(mutate(good, "Section __.\n",
               "Module Shadow.\n  Module Checked.\n"
               "    Definition strong_universal := I.\n  End Checked.\n"
               "End Shadow.\nImport Shadow.\nSection __.\n"),
        name, "an Import/Export",
        "a second Module Checked brought into scope by Import")
lookalike = gen_checker.LEGACY_AUDIT.replace(
    "Print Assumptions Checked.strong_universal.",
    "Print Assumptions OmniChecked.omni_strong_universal.")
# The audit block holds `"` (the idtac tags), so commenting it out is
# itself the string-in-comment shape and is refused as such.
refused(mutate(good, gen_checker.LEGACY_AUDIT,
               "(* " + gen_checker.LEGACY_AUDIT + " *)\n" + lookalike),
        name, "a comment holds a",
        "audit block commented out, lookalike printing the omni theorem")
refused(mutate(good, CHECKED_SPEC,
               "Module LinuxProcessSemantics.\nModule Examples.\nModule %s.\n"
               "Module Proof.\n  Definition strong_universal := I.\n"
               "End Proof.\nEnd %s.\nEnd Examples.\nEnd LinuxProcessSemantics.\n"
               % (name, name) + CHECKED_SPEC),
        name, "declares modules",
        "a local module chain shadowing the fully-qualified theorem")
# A local `Module Equivalence` whose `Module Type SPEC` demands nothing
# keeps every pinned byte live and in order; an ascription that named
# `Equivalence.SPEC` partly qualified would then check nothing
# (`strong_universal := I` would be accepted under it).
refused(mutate(good, CHECKED_SPEC,
               "Module Type ANY. End ANY.\nModule Equivalence.\n"
               "  Module Type SPEC (S : ANY) (T : ANY). End SPEC.\n"
               "End Equivalence.\n" + CHECKED_SPEC),
        name, "declares modules",
        "a local Module Equivalence with an empty SPEC")
refused(mutate(good, CHECKED_SPEC,
               "Declare Module Equivalence : ANY.\n" + CHECKED_SPEC),
        name, "declares modules", "a Declare Module Equivalence")
refused(mutate(good, CHECKED_SPEC,
               'Declare ML Module "shadow_plugin".\n' + CHECKED_SPEC),
        name, "contains a Load/Declare", "a Declare ML Module")
# A lookalike audit block AHEAD of the pinned one leaves the pinned block
# intact and unique, yet the first <strong_universal> block a consumer
# reads then carries another theorem's assumptions.
refused(mutate(good, gen_checker.LEGACY_AUDIT,
               lookalike + gen_checker.LEGACY_AUDIT),
        name, "<strong_universal> must be emitted exactly once",
        "a lookalike <strong_universal> block ahead of the real one")
expect(gen_checker.MODULE_DECL.findall(
           "Module  Checked <: X.\nModule Type T. Declare Module M : T. "
           "Module OmniChecked.") == ["Checked", "T", "M", "OmniChecked"],
       "the module census sees Module, Module Type and Declare Module")
refused(mutate(good,
               "From LinuxProcessSemantics.Examples.%s Require Proof.\n" % name,
               ""),
        name, "Require lines", "the Require of Proof dropped")
refused(mutate(good, "Abort.\n", "Abort.\nParameter leak : False.\n"),
        name, "Parameter", "a Parameter declared")
# Coq lexes a string inside a comment, so the `*)` inside `"` does not
# close it: to Coq the ascription below is commented out and the
# `Module  Checked` (two spaces) is the live one.
refused(mutate(good, legacy,
               '(* " *)\n' + legacy + '" *)\nModule  Checked.\n'
               "  Definition strong_universal := I.\nEnd Checked.\n"),
        name, "a comment holds a", "string-in-comment hiding the ascription")
refused(mutate(good, "Section __.\n",
               "Module Import Shadow.\n  Module  Checked.\n"
               "    Definition strong_universal := I.\n  End Checked.\n"
               "End Shadow.\nSection __.\n"),
        name, "an Import/Export",
        "`Module Import` shadow with a double-spaced Module  Checked")
refused(mutate(good, "Section __.\n",
               "Module Shadow.\n  Module  Checked.\n"
               "    Definition strong_universal := I.\n  End Checked.\n"
               "End Shadow. Import Shadow.\nSection __.\n"),
        name, "an Import/Export", "same-line `End X. Import X.` shadow")
refused(mutate(good, gen_checker.LEGACY_AUDIT,
               '(* " *)\n' + gen_checker.LEGACY_AUDIT + '" *)\n' + lookalike),
        name, "a comment holds a",
        "string-in-comment hiding the audit block behind a lookalike")
# A comment, nested ones included, becomes one space: a token break, as
# Rocq reads it, so the words on either side stay two words.
expect(gen_checker.strip_coq_comments("a (* b (* c *) d *) e") == "a   e",
       "nested Coq comments are replaced whole by one space")
expect(gen_checker.strip_coq_comments("Import(**)Shadow") == "Import Shadow",
       "a comment between two words leaves them two words")
expect(gen_checker.strip_coq_comments('a (* " *) b') is None,
       "a `\"` inside a comment is reported, not guessed at")
expect(len(gen_checker.MODULE_CHECKED.findall("Module  Checked. Module Checked2")) == 1
       and len(gen_checker.CHECKED_SU.findall("Checked . strong_universal OmniChecked.omni_strong_universal")) == 1,
       "the uniqueness counts normalise whitespace and match whole names")

# --- the name sets must agree -------------------------------------------------
tmp = tempfile.mkdtemp(prefix="gen_checker_test_")
try:
    for name in names[:2]:
        os.makedirs(os.path.join(tmp, name))
        with open(os.path.join(tmp, name, "Proof.v"), "w") as f:
            f.write("(* stub *)\n")
    rule = ("(rule (target Checker.v) (action (run python3 "
            "%%{project_root}/tools/gen_checker.py %s --out %%{target})))\n")

    with open(os.path.join(tmp, "dune"), "w") as f:
        f.write(rule % names[0] + rule % names[1])
    expect(gen_checker.check_examples(tmp) == [],
           "a tree whose rules and Proof.v agree is accepted")

    with open(os.path.join(tmp, "dune"), "w") as f:
        f.write(rule % names[0])
    problems = gen_checker.check_examples(tmp)
    expect(len(problems) == 1 and problems[0].startswith(names[1])
           and "no Checker.v rule" in problems[0],
           "a Proof.v with no Checker.v rule -> refused naming it (%r)"
           % problems)

    with open(os.path.join(tmp, "dune"), "w") as f:
        f.write(rule % names[0] + "; " + rule % names[1])
    problems = gen_checker.check_examples(tmp)
    expect(len(problems) == 1 and problems[0].startswith(names[1])
           and "no Checker.v rule" in problems[0],
           "a rule only inside a `;` comment does not count (%r)" % problems)

    with open(os.path.join(tmp, "dune"), "w") as f:
        f.write(rule % names[0] + rule % names[1] + rule % "ghost_ns")
    problems = gen_checker.check_examples(tmp)
    expect(len(problems) == 1 and problems[0].startswith("ghost_ns")
           and "no Proof.v" in problems[0],
           "a rule for an example with no Proof.v -> refused naming it (%r)"
           % problems)

    with open(os.path.join(tmp, "dune"), "w") as f:
        f.write("; no rules\n")
    problems = gen_checker.check_examples(tmp)
    expect(any("no Checker.v rule at all" in p for p in problems),
           "a dune with no rule at all -> refused (%r)" % problems)

    # --- the command line itself -------------------------------------------
    real = os.path.join(HERE, "gen_checker.py")
    r = subprocess.run([sys.executable, real, "--check",
                        "--examples-dir", EXAMPLES],
                       capture_output=True, text=True)
    expect(r.returncode == 0 and "%d examples" % len(names) in r.stdout,
           "--check on the real tree exits 0 (%r)" % r.stdout.strip())
    broken = os.path.join(tmp, "gen_checker_broken.py")
    with open(real) as f:
        src = f.read()
    # The anchor occurs in the SPEC form's ascription part SPEC_ASCRIPTION
    # and, after it, in the pins (LEGACY_ASCRIPTION, the first pin, and the
    # SPEC form's whole-code pin); rewire only the first (the part), so the
    # pins stay what they were and must refuse the rewired part.
    anchor = ("LinuxProcessSemantics.Examples.{name}.Proof.strong_universal.\n"
              "End Checked.")
    first_pin = src.find("\nLEGACY_ASCRIPTION = ")
    assert first_pin > 0 and src.count(anchor, 0, first_pin) == 1, \
        "the part, and nothing else, holds the anchor before the first pin"
    with open(broken, "w") as f:
        f.write(src.replace(anchor, anchor.replace(".strong_universal.",
                                                   ".omni_strong_universal."), 1))
    r = subprocess.run([sys.executable, broken, "--check",
                        "--examples-dir", EXAMPLES],
                       capture_output=True, text=True)
    spec_names = [n for n in names if n not in gen_checker.SPEC_ON]
    expect(r.returncode == 1
           and sum(LEGACY_ALTERED in line for line in r.stderr.splitlines())
           == len(spec_names),
           "--check with strong_universal wired to the omni theorem exits 1, "
           "one legacy line per SPEC example (rc=%d)" % r.returncode)
    r = subprocess.run([sys.executable, real, "--check", "some_name"],
                       capture_output=True, text=True)
    expect(r.returncode != 0, "--check with a <name> is refused")
finally:
    shutil.rmtree(tmp)

# === rows G1 to G6, G8 and G9: OSSV-962, the review findings ================
# The review is dispatch://OSSV-811/artifact/thermo-pair-bafab37b-md, of
# theorem-labs/rocq-linux-process-semantics#153.  DR n and CQ n are its
# deep-review and code-quality findings; R n is requirement n of
# dispatch://OSSV-962/spec; NS is the defect of trusted names written partly
# qualified, which a library that Proof.v requires could take over.
spec_examples = [n for n in names if n not in gen_checker.SPEC_ON]
on_examples = sorted(gen_checker.SPEC_ON)
spec_ex = spec_examples[0]
on_ex = on_examples[0]
rendered = {n: gen_checker.render(n) for n in names}

# --- G1 (CQ1; R4): each SPEC_ON entry a record, each SPEC_ON part pin's slots -
# Every Checker's acceptance comes from the rows under "the real thing is
# accepted" above: each rendered Checker passes check_text, which requires
# its code, blank space collapsed, to equal its form's whole-code pin and
# each part pin of the form to occur once in it (the pins' positive, CQ2;
# R2 positive), and check_examples of the tree is [].  G1 checks each
# SPEC_ON entry's fields and each SPEC_ON part pin's slots: check_text
# formats a part pin with all of slots(name), theorem and witness
# included, so a pin that read {theorem} or {witness} would pass there and
# no longer pin SPEC_ON_THEOREM or WITNESS_SUFFIX.  Here each SPEC_ON part
# pin is formatted with name, hyp and checker_text alone.  The acceptance
# rows hold the whole-code pins' slots and the SPEC pins': check_text
# formats a whole-code pin with name and, in the SPEC_ON form, hyp alone,
# and the SPEC pins with name alone, so a pin with another slot stops the
# run there with a KeyError.
for n in on_examples:
    entry = gen_checker.SPEC_ON[n]
    fields = (sorted(f.name for f in dataclasses.fields(entry))
              if dataclasses.is_dataclass(entry) else [])
    expect(fields == ["checker_text", "hyp", "proof_text"]
           and getattr(entry, "hyp", None) == "operands_inside_model",
           "G1: SPEC_ON[%r] is a record with exactly the fields hyp, "
           "proof_text and checker_text, hyp operands_inside_model "
           "(a %s with fields %r)" % (n, type(entry).__name__, fields))
record = form_record("SPEC_ON", "G1")
if record is not None:
    for ex in on_examples:
        entry = gen_checker.SPEC_ON.get(ex)
        values = {"name": ex, "hyp": getattr(entry, "hyp", None),
                  "checker_text": getattr(entry, "checker_text", None)}
        for field in ("pinned_ascription", "pinned_audit"):
            what = "G1: FORMS['SPEC_ON'].%s formatted for %s" % (field, ex)
            pin = getattr(record, field, None)
            if not isinstance(pin, str):
                expect(False, "%s: the field is a text" % what)
                continue
            try:
                pin.format(**values)
                error = None
            except (KeyError, IndexError, ValueError) as e:
                error = e
            expect(error is None, "%s: its slots are among %s%s"
                   % (what, " and ".join(sorted(values)),
                      "" if error is None else " (got %r)" % error))
# A SPEC_ON entry's hyp fills the {hyp} slot of the render and of the
# whole-code pin alike, so the pin cannot judge what it holds: check_text
# refuses a hyp that does not match IDENT.  The entry is swapped for one
# whose hyp ends in a sentence of its own, then restored.
entry = gen_checker.SPEC_ON.get(on_ex)
what = "G1: SPEC_ON[%r] with a hyp that does not match IDENT" % on_ex
if not dataclasses.is_dataclass(entry):
    expect(False, "%s: the entry is a dataclass record" % what)
else:
    gen_checker.SPEC_ON[on_ex] = dataclasses.replace(
        entry, hyp=entry.hyp + ". Definition nth := I")
    try:
        census_refuses(gen_checker.render(on_ex), on_ex, HYP_NEEDLE, what)
    finally:
        gen_checker.SPEC_ON[on_ex] = entry

# --- G2 (CQ1): one census, each rule's needle the same in both forms ---------
# One row per census rule and per form that has the rule: a mutation of
# that form's rendered Checker that breaks the rule, refused with the fixed
# text the rule's message holds in both forms.  The SPEC form is tried on
# one example, the SPEC_ON form on each.
SECTION = "Section __.\n"


def before(anchor, line):
    return lambda text, name, what: replaced(text, anchor, line + anchor, what)


def alias_checked(text, name, what):
    return replaced(text, "End Checked.\n",
                    "End Checked.\n"
                    "Definition su_alias := Checked.strong_universal.\n", what)


def rewire_checked(text, name, what):
    if name in gen_checker.SPEC_ON:
        old, new = ("strong_universal_operands_inside",
                    "operands_inside_model_witness")
    else:
        old, new = "strong_universal", "omni_strong_universal"
    return replaced(text, ".Proof.%s.\nEnd Checked.\n" % old,
                    ".Proof.%s.\nEnd Checked.\n" % new, what)


def swap_audit_head(text, name, what):
    return replaced(
        text, '  idtac "<strong_universal>".\n  idtac "<PrintAssumptions>".\n',
        '  idtac "<PrintAssumptions>".\n  idtac "<strong_universal>".\n', what)


def swap_image_requires(text, name, what):
    source = ("From LinuxProcessSemantics.Examples.%s Require SourceMemImage.\n"
              % name)
    target = ("From LinuxProcessSemantics.Examples.%s Require TargetMemImage.\n"
              % name)
    return replaced(text, source + target, target + source, what)


def admit_audit(text, name, what):
    return replaced(text, "Abort.\n", "Admitted.\n", what)


def swap_omni_images(text, name, what):
    m = re.search(r"^Module OmniChecked <: (\S+) (\S+) (\S+)\.\n", text, re.M)
    if m is None:
        expect(False, "%s: the rendering ascribes OmniChecked to a type of "
               "two images" % what)
        return None
    return (text[:m.start()] + "Module OmniChecked <: %s %s %s.\n"
            % (m.group(1), m.group(3), m.group(2)) + text[m.end():])


def omni_first(text, name, what):
    legacy, omni, end = ("Module Checked <: ", "Module OmniChecked <: ",
                         "End OmniChecked.\n")
    counts = [text.count(s) for s in (legacy, omni, end)]
    if counts != [1, 1, 1]:
        expect(False, "%s: the rendering holds %r, %r and %r once each "
               "(found %r)" % (what, legacy, omni, end, counts))
        return None
    begin, stop = text.index(omni), text.index(end) + len(end)
    rest = text[:begin] + text[stop:]
    at = rest.index(legacy)
    return rest[:at] + text[begin:stop] + "\n" + rest[at:]


# The first line of the hypothesis as the comment above `Module Hyp` prints
# it; the restated `Definition` in the code differs from it by its names.
HYP_COMMENT_LINE = ("    Definition operands_inside_model (inp : ProcInput) "
                    ": Prop :=\n")


def alter_hyp_comment(text, name, what):
    return replaced(text, HYP_COMMENT_LINE,
                    HYP_COMMENT_LINE.replace("(inp :", "(input :"), what)


BOTH = ("SPEC", "SPEC_ON")
CENSUS = (
    ('a `"` in a comment', 'a comment holds a `"`', BOTH,
     before(SECTION, '(* a "quoted" word *)\n')),
    ("a second Module Checked", "`Module Checked` must occur exactly once",
     BOTH, before(SECTION, "Module Checked.\nEnd Checked.\n")),
    ("an alias of Checked.strong_universal",
     "`Checked.strong_universal` must occur exactly once", BOTH,
     alias_checked),
    ("SPEC_ON named in a SPEC example",
     "only the examples in gen_checker.SPEC_ON may", ("SPEC",),
     before(SECTION, "Check LinuxProcessSemantics.EquivalenceDefinition."
            "Equivalence.SPEC_ON.\n")),
    ("Checked wired to another theorem", ASCRIPTION_NEEDLE, BOTH,
     rewire_checked),
    ("the audit's first two lines swapped", AUDIT_NEEDLE, BOTH,
     swap_audit_head),
    ("the image Require lines swapped",
     "the Require lines for Equivalence and the example's Proof are "
     "missing or altered", BOTH, swap_image_requires),
    ("an Import", "contains an Import/Export", BOTH,
     before(SECTION, "Import Checked.\n")),
    ("a Load", "contains a Load/Declare", BOTH,
     before(SECTION, "Load Shadow.\n")),
    ("the audit goal Admitted",
     "contains an Admitted/Axiom/Parameter/Hypothesis/Variable/Conjecture/"
     "admit", BOTH, admit_audit),
    ("an audit tag emitted twice", "must be emitted exactly once", BOTH,
     before("Abort.\n", '  idtac "</strong_universal>".\n')),
    ("a third Print Assumptions", "exactly two Print Assumptions are allowed",
     BOTH, before("Abort.\n", "  Print Assumptions I.\n")),
    ("a module outside the list", "declares modules", BOTH,
     before(SECTION, "Module Shadow.\nEnd Shadow.\n")),
    ("a sixth Require", "must hold exactly the five pinned Require lines",
     BOTH, before(SECTION, "Require Equivalence.\n")),
    ("`Check Nat.add.`: a qualified name outside the Checker's prefixes",
     (PREFIX_NEEDLE, "`Nat.add`"), BOTH, before(SECTION, "Check Nat.add.\n")),
    ("a trusted name unqualified", "must be written as its absolute name",
     BOTH, before(SECTION, "Check Source.\n")),
    ("the omni ascription's images swapped",
     ("the omni ascription", "is missing"), ("SPEC",), swap_omni_images),
    ("the omni ascription before the legacy one",
     "the legacy ascription must come before the omni one", ("SPEC",),
     omni_first),
    ("the hypothesis comment altered",
     "the hypothesis's text is not printed in the Checker.v", ("SPEC_ON",),
     alter_hyp_comment),
)
for rule, needle, forms, mutation in CENSUS:
    for ex in [spec_ex] + on_examples:
        form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
        if form in forms:
            what = "G2: %s form, %s: %s" % (form, ex, rule)
            census_refuses(mutation(rendered[ex], ex, what), ex, needle, what)

# --- G3 (DR1; R1, R5): the SPEC_ON Checker restates and binds the hypothesis -
# Inside `Module Hyp`, after `hyp_witness` and a comment, the entry's
# checker_text (every model name absolute) and `hyp_restated`, proved by
# `reflexivity`: Rocq then holds Proof's hypothesis to the restatement.
BINDING_TAIL = ("  Lemma hyp_restated : hyp = operands_inside_model.\n"
                "  Proof. reflexivity. Qed.\n")
for n in on_examples:
    restated = spec_on_field(n, "checker_text", "G3")
    if restated is None:
        continue
    text = rendered[n]
    start = text.find("Module Hyp <: ")
    stop = text.find("End Hyp.\n", start)
    hyp_module = (text[start:stop + len("End Hyp.\n")] if 0 <= start < stop
                  else "")
    block = "  " + restated + "\n" + BINDING_TAIL + "End Hyp.\n"
    block_at = len(hyp_module) - len(block)
    witness_at = hyp_module.find("\n  Definition hyp_witness := ")
    comment_at = hyp_module.find("\n  (** [hyp] restated")
    comment = hyp_module[comment_at + 1:block_at]
    expect(hyp_module.endswith(block) and 0 <= witness_at < comment_at
           and comment.endswith(" *)\n") and comment.count("*)") == 1,
           "G3: %s: Module Hyp holds, after hyp_witness and the restatement "
           "comment, checker_text, hyp_restated and its reflexivity proof, "
           "then End Hyp." % n)
    tokens = QUALIFIED.findall(restated)
    stray = [t for t in tokens if not t.startswith(MODEL_PREFIX)]
    expect(tokens and not stray,
           "G3: every dotted token of SPEC_ON[%r].checker_text is absolute, "
           "under %s (not: %r)" % (n, MODEL_PREFIX, stray))
    expect("[]" not in restated,
           "G3: SPEC_ON[%r].checker_text holds no `[]`" % n)
holding = [n for n in spec_examples if "hyp_restated" in rendered[n]]
expect(holding == [],
       "G3: no SPEC example's Checker holds hyp_restated (holding: %r)"
       % holding)

# --- G4 (NS; R5): every trusted name absolute, the own modules short ---------
OWN_MODULES = {"SPEC": ("Checked", "OmniChecked", "SourceWf", "TargetWf"),
               "SPEC_ON": ("Hyp", "Checked", "SourceWf", "TargetWf")}
# The five Require lines name libraries by their logical path, which a
# loaded library cannot change: they are outside the rule.
REQUIRE_LINES = '''\
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.Examples.{name} Require SourceMemImage.
From LinuxProcessSemantics.Examples.{name} Require TargetMemImage.
From LinuxProcessSemantics.Examples.{name} Require Proof.
'''
# Each trusted name in the partly qualified form that the Checkers wrote
# before the trusted names were absolute, per form.
PARTIAL_NAMES_BOTH = [
    "Equivalence.IMAGE_WF", "Equivalence.image_entry_fetchable",
    "Equivalence.image_phdrs_readable", "Equivalence.image_brk_satisfiable",
    "SourceMemImage.Source", "SourceMemImage.Source.loaded_segments",
    "SourceMemImage.Source.init_pc", "SourceMemImage.Source.phdrs",
    "TargetMemImage.Target", "TargetMemImage.Target.loaded_segments",
    "TargetMemImage.Target.init_pc", "TargetMemImage.Target.phdrs"]
PARTIAL_NAMES = {
    "SPEC": PARTIAL_NAMES_BOTH + ["Equivalence.SPEC",
                                  "OmniEquivalence.OMNI_SPEC"],
    "SPEC_ON": PARTIAL_NAMES_BOTH + [
        "Equivalence.INPUT_HYP", "Equivalence.SPEC_ON", "State.ProcInput",
        "State.in_argv", "State.in_fs", "State.in_cwd", "State.path_max",
        "Fs.WalkMode", "Fs.WalkFull", "Fs.WalkCreate", "Fs.resolve",
        "Fs.ROutside"]}


def absolute(partial, name):
    """The absolute name of the trusted name PARTIAL in NAME's Checker."""
    head = partial.split(".")[0]
    if head in ("Equivalence", "OmniEquivalence"):
        return "LinuxProcessSemantics.EquivalenceDefinition." + partial
    if head in ("SourceMemImage", "TargetMemImage"):
        return "LinuxProcessSemantics.Examples.%s.%s" % (name, partial)
    return "LinuxProcessSemantics.LinuxProcessSem." + partial


def code_names(text, name):
    """The qualified names of TEXT's code, read as gen_checker.check_names
    reads it: comments and the five Require lines left out, string
    literals kept; None if a comment holds a `"`."""
    live = gen_checker.strip_coq_comments(text)
    if live is None:
        return None
    for line in REQUIRE_LINES.format(name=name).splitlines(True):
        live = live.replace(line, "")
    return QUALIFIED.findall(live)


for n in names:
    form = "SPEC_ON" if n in gen_checker.SPEC_ON else "SPEC"
    found = code_names(rendered[n], n)
    prefixes = tuple(p.format(name=n) for p in LIBRARY_PREFIXES)
    stray = None if found is None else sorted(set(
        t for t in found if not t.startswith(prefixes)
        and t.split(".")[0] not in OWN_MODULES[form]))
    expect(stray == [],
           "G4: every qualified name in %s's Checker code starts with one of "
           "LIBRARY_PREFIXES or with one of its own modules (not: %r)"
           % (n, stray))
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    for partial in PARTIAL_NAMES[form]:
        what = "G4: %s form, %s: `%s` written partly qualified" % (form, ex,
                                                                   partial)
        census_refuses(token_replaced(rendered[ex], absolute(partial, ex),
                                      partial, what),
                       ex, "`%s`" % partial, what)
    image_wf = absolute("Equivalence.IMAGE_WF", ex)
    what = "G4: %s: `Source` unqualified in Module SourceWf's ascription" % ex
    census_refuses(replaced(rendered[ex], "Module SourceWf <: %s %s.\n"
                            % (image_wf, absolute("SourceMemImage.Source", ex)),
                            "Module SourceWf <: %s Source.\n" % image_wf, what),
                   ex, "`Source`", what)
for ex, partial, written, how in (
        (spec_ex, "Equivalence.SPEC", "SPEC", "unqualified"),
        (on_ex, "State.ProcInput", "ProcInput",
         "unqualified in the restatement"),
        (on_ex, "Fs.resolve", "LinuxProcessSem.Fs.resolve",
         "qualified from a middle component"),
        (spec_ex, "Equivalence.SPEC", "EquivalenceDefinition.Equivalence.SPEC",
         "qualified from a middle component")):
    what = "G4: %s: `%s` %s" % (ex, written, how)
    census_refuses(token_replaced(rendered[ex], absolute(partial, ex), written,
                                  what),
                   ex, "`%s`" % written, what)
# Hardening of rule (a): a qualified name passes only when it starts with
# one of LIBRARY_PREFIXES -- LinuxProcessSemantics.EquivalenceDefinition.,
# LinuxProcessSemantics.LinuxProcessSem. or the example's own
# LinuxProcessSemantics.Examples.<name>. -- or with one of its own modules.
# A token that merely starts with `LinuxProcessSemantics.` does not pass,
# and neither does an absolute name of Stdlib, which the Checker requires
# but whose prefix is none of them.  A component left out, another
# example's Proof, another library of the tree and a name of Stdlib are
# each refused by name; the honest renderings, which hold only those
# prefixes, pass (the rows under "the real thing is accepted").
for ex in (spec_ex, on_ex):
    other = next(n for n in names if n != ex)
    for token, how in (
            ("LinuxProcessSemantics.Examples.Proof.strong_universal",
             "a missing component"),
            ("LinuxProcessSemantics.Examples.%s.Proof.strong_universal"
             % other, "another example's Proof"),
            ("LinuxProcessSemantics.Common.StepTac.vm_refl_bv",
             "a library outside LIBRARY_PREFIXES"),
            ("Stdlib.Lists.List.map",
             "a library the Checker requires, outside LIBRARY_PREFIXES")):
        what = "G4: %s: `Check %s.` (%s)" % (ex, token, how)
        census_refuses(replaced(rendered[ex], SECTION,
                                "Check %s.\n%s" % (token, SECTION), what),
                       ex, (PREFIX_NEEDLE, "`%s`" % token), what)

# Paths A and B (review 6096943242): no rule reads string-stripped text.
# The census's counts and check_names once read the code with each string
# literal cut out by a regex, so that a word inside a string went
# uncounted, while the pins and the audit tags read the strings.  The
# regex is not Coq's lexer.  Path A: after `Notation "x |"" y"`, Rocq
# lexes `|"` as one token where the regex opens a string, so the code
# between two `Check 1 |" 2.` lines dropped out of the census (A1, a
# shadowing `Module Checked` brought in by Import) and out of check_names
# (A2, `Module SourceWf` ascribed partly qualified).  Path B: the pinned
# ascription held in an idtac string met the pin, while the census saw
# one `Module Checked`, unsealed.  Each is refused in both forms.
BAR_NOTATION = 'Notation "x |"" y" := (x + y) (at level 50).\n'
BAR_CHECK = 'Check 1 |" 2.\n'
SHADOW = ("Module Shadow. Module Checked. Definition strong_universal := I. "
          "End Checked. End Shadow.\nImport Shadow.\n")


def pin_in_string(text, name, what):
    """Path B: TEXT with its `Module Checked <: ` block replaced by an
    unsealed `Module Checked` that defines the theorem the block ascribes,
    with the form's pinned ascription, each `"` doubled, held in an idtac
    string ahead of it; None, after a FAIL naming WHAT, when TEXT holds no
    such block or the form record no pinned ascription."""
    key = "SPEC_ON" if name in gen_checker.SPEC_ON else "SPEC"
    record = form_record(key, what)
    if record is None:
        return None
    pin = getattr(record, "pinned_ascription", None)
    start = text.find("Module Checked <: ")
    end = text.find("End Checked.\n", start)
    theorem = re.search(r"^  Definition strong_universal := \S+\n",
                        text[start:end] if 0 <= start < end else "", re.M)
    if not isinstance(pin, str) or theorem is None:
        expect(False, "%s: FORMS[%r] has the text field pinned_ascription, "
               "and the rendering a `Module Checked <: ` block defining "
               "strong_universal" % (what, key))
        return None
    held = pin.format(**gen_checker.slots(name)).replace('"', '""')
    return (text[:start] + 'Goal True. idtac "%s". Abort.\n' % held
            + "Module Checked.\n" + theorem.group(0) + "End Checked.\n"
            + text[end + len("End Checked.\n"):])


def source_wf_between_bars(text, name, what):
    """Path A2: TEXT with `Module SourceWf` ascribed partly qualified, the
    module between two `|"` tokens."""
    text = replaced(text, "Module SourceWf <: %s %s.\n"
                    % (absolute("Equivalence.IMAGE_WF", name),
                       absolute("SourceMemImage.Source", name)),
                    BAR_NOTATION + BAR_CHECK + "Module SourceWf <: "
                    "Equivalence.IMAGE_WF SourceMemImage.Source.\n", what)
    if text is None:
        return None
    return replaced(text, "End SourceWf.\n", "End SourceWf.\n" + BAR_CHECK,
                    what)


ABSOLUTE_NEEDLE = "must be written as its absolute name"
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    for path, needle, mutation in (
            ("Path B: the pinned ascription in an idtac string, "
             "`Module Checked` unsealed",
             "`Module Checked` must occur exactly once", pin_in_string),
            ('Path A1: a shadowing `Module Checked` and its Import between '
             'two `|"` tokens', "contains an Import/Export",
             before(SECTION, BAR_NOTATION + BAR_CHECK + SHADOW + BAR_CHECK)),
            ('Path A2: `Module SourceWf` ascribed partly qualified between '
             'two `|"` tokens (`Equivalence.IMAGE_WF`)',
             (ABSOLUTE_NEEDLE, "`Equivalence.IMAGE_WF`"),
             source_wf_between_bars),
            ('Path A2: `Module SourceWf` ascribed partly qualified between '
             'two `|"` tokens (`SourceMemImage.Source`)',
             (ABSOLUTE_NEEDLE, "`SourceMemImage.Source`"),
             source_wf_between_bars)):
        what = "G4: %s form, %s: %s" % (form, ex, path)
        census_refuses(mutation(rendered[ex], ex, what), ex, needle, what)

# Path C (OSSV-962 test round 6): the comment stripper is not Coq's lexer
# either.  After `Notation "x |(* y *)| z"`, Rocq 9.2 lexes `|(*` and `*)|`
# as tokens, so the text between them is code, while strip_coq_comments
# opens a comment at the `(*` and cuts that code out of every rule's view.
# The notation's own string closes the comment before its quote, so
# --check does not refuse it as a `"` in a comment.  Rocq builds such a
# Checker, and its code writes a trusted name partly qualified, which R5
# says --check refuses; it is refused in both forms, whatever rule says so.
PIPE_COMMENT_NOTATION = 'Notation "x |(* y *)| z" := (x + y + z) (at level 50).\n'
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    what = ("Path C: %s form, %s: `Equivalence.image_brk_satisfiable` "
            "written partly qualified between the `|(*` and `*)|` tokens "
            "of a notation" % (form, ex))
    text = replaced(rendered[ex], SECTION, PIPE_COMMENT_NOTATION
                    + "Check 0 |(* (let _ := Equivalence.image_brk_satisfiable"
                    " in 0) *)| 0.\n" + SECTION, what)
    if text is not None:
        problems = gen_checker.check_text(text, ex)
        expect(problems and all(p.startswith(ex + ": ") for p in problems),
               "%s -> refused (got %r)" % (what, problems))

# The Notation and Infix rule (OSSV-962 round 7): Paths A and C each need
# a notation that adds a token to Rocq's lexer, and the parts declare
# none, so --check refuses every command that adds one.  One row per
# command, in each form, the command alone before `Section __.`; the
# lines hold no other word rule's word, so a generator without this rule
# refuses them only through the allowlist and the whole-code pin, without
# NOTATION_NEEDLE, and the row fails.
NOTATION_NEEDLE = "contains the word Notation or Infix"
NOTATION_COMMANDS = (
    'Notation "x |"" y" := (x + y) (at level 50).',
    'Infix "+++" := plus (at level 50).',
    'Reserved Notation "x ++++ y" (at level 50).',
    'Reserved Infix "+++++" (at level 50).',
    'Tactic Notation "my_idtac" := idtac.',
    'Ltac2 Notation "my_unit" := ().',
    'Local Notation "x +l y" := (x + y) (at level 50).',
    'Global Infix "+g" := plus (at level 50).',
    '#[local] Notation "x +a y" := (x + y) (at level 50).')
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    for command in NOTATION_COMMANDS:
        what = "Notation rule: %s form, %s: `%s`" % (form, ex, command)
        census_refuses(before(SECTION, command + "\n")(rendered[ex], ex, what),
                       ex, NOTATION_NEEDLE, what)
# The rule's read of the text with its comments kept finds a command that
# only a comment holds, which a token holding `(*` would make code to
# Rocq.  The command in the comment holds no `"`: a comment holding one
# gets the quote refusal before any rule runs.
what = ("Notation rule: SPEC form, %s: a Notation command inside a comment "
        "(the text with its comments kept)" % spec_ex)
census_refuses(before(SECTION, "(* Notation x := 0. *)\n")(
    rendered[spec_ex], spec_ex, what), spec_ex, NOTATION_NEEDLE, what)
# A word that a comment splits is two words to Rocq 9.2:
# `Nota(* *)tion "x" := 0.` is `Nota tion ...`, "illegal begin of vernac",
# not a Notation command.  The row holds that the split word is refused,
# by the allowlist.  It does not hold the one-space read of the comment:
# with the comment deleted, the allowlist refuses `Notation "x" := 0` as
# well.  The comment-split rows below and the strip_coq_comments rows
# above (`Import(**)Shadow`) hold that read.
what = ("allowlist: SPEC form, %s: `Nota(* *)tion`, the two words "
        "`Nota tion`" % spec_ex)
census_refuses(before(SECTION, 'Nota(* *)tion "x" := 0.\n')(
    rendered[spec_ex], spec_ex, what), spec_ex, SENTENCE_NEEDLE, what)

# The lexer rows: with no notation, each is a place where --check's
# reading of the text and Rocq's could differ, and each is held.
# - A nested comment: Rocq and strip_coq_comments both count the nesting,
#   so an Import inside the outer comment is dead to both (accepted, no
#   rule tripped) and one after it is live to both (refused).
# - `(*` inside a string: Rocq reads the Import after the string as code;
#   the stripper opens a comment at the `(*`, meets the string's closing
#   `"` inside it and gives the quote refusal.
# - `*)` inside a string outside any comment: the stripper ignores `*)` at
#   depth 0, as Rocq does, so the Import after it is live to both.
# - A string inside a comment: refused outright, the CENSUS row
#   'a `"` in a comment' under G2.
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    what = "lexer: %s form, %s: an Import inside a nested comment" % (form, ex)
    text = replaced(rendered[ex], SECTION,
                    "(* (* *) Import Checked. *)\n" + SECTION, what)
    if text is not None:
        problems = gen_checker.check_text(text, ex)
        expect(problems == [], "%s -> accepted (got %r)" % (what, problems))
    for how, line, needle in (
            ("an Import after a nested comment",
             "(* (* *) *) Import Checked.", "contains an Import/Export"),
            ("`(*` inside a string, an Import after it",
             'Check "(*". Import Checked. Check "*)".', 'a comment holds a `"`'),
            ("`*)` inside a string outside any comment, an Import after it",
             'Check "*)". Import Checked.', "contains an Import/Export")):
        what = "lexer: %s form, %s: %s" % (form, ex, how)
        census_refuses(before(SECTION, line + "\n")(rendered[ex], ex, what),
                       ex, needle, what)

# The allowlist.  The census once listed the commands it refused, so every
# command it did not name went past it: `Include` of a Proof.v module
# whose notations make `|(*` and `*)|` tokens opens those notations, and
# Open Scope, Ltac, Hint, Coercion or a command behind an attribute or a
# locality was never looked at.  It is now an allowlist of the sentences
# the two forms emit, gen_checker.SENTENCE_SHAPES: every sentence of the
# code must fullmatch one, so a command that no rule names is refused all
# the same.  One row per text, in each form, the text before
# `Section __.`, refused naming the allowlist's fixed text.  The Definition
# behind each prefix fits a shape alone, so the prefix is what the
# allowlist refuses: the control row, `Definition x := I.` alone, gets no
# allowlist refusal, and the whole-code pin refuses it, as it refuses any
# text the template does not hold.
ALLOWLIST_TEXTS = (
    "Include LinuxProcessSemantics.Examples.{name}.Proof.Toks.",
    "Export Checked.",
    "Open Scope nat_scope.",
    "Ltac my_tac := idtac.",
    "Hint Resolve I : core.",
    "Coercion id : nat >-> nat.",
    "Canonical Structure x.",
    "Set Implicit Arguments.",
    "#[local] Definition x := I.",
    "Local Definition x := I.",
    "Module Type Shadow.\nEnd Shadow.",
    "Print Module LinuxProcessSemantics.EquivalenceDefinition.Equivalence.",
    # A module defined by `:=`, refused by the Module shape, which allows
    # names alone after `<:`.
    "Module SourceWf2 <: LinuxProcessSemantics.EquivalenceDefinition."
    "Equivalence.IMAGE_WF LinuxProcessSemantics.Examples.{name}."
    "SourceMemImage.Source := LinuxProcessSemantics.Examples.{name}."
    "Proof.Toks.")
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    what = ("allowlist: %s form, %s: `Definition x := I.` alone, which fits "
            "a shape" % (form, ex))
    text = replaced(rendered[ex], SECTION, "Definition x := I.\n" + SECTION,
                    what)
    if text is not None:
        problems = gen_checker.check_text(text, ex)
        expect(problems and all(p.startswith(ex + ": ") for p in problems)
               and any(PIN_NEEDLE in p for p in problems)
               and not any(SENTENCE_NEEDLE in p for p in problems),
               "%s -> refused naming %r, and not by the allowlist (got %r)"
               % (what, PIN_NEEDLE, problems))
    for line in ALLOWLIST_TEXTS:
        line = line.format(name=ex)
        what = "allowlist: %s form, %s: `%s`" % (form, ex,
                                                 line.replace("\n", " "))
        census_refuses(before(SECTION, line + "\n")(rendered[ex], ex, what),
                       ex, SENTENCE_NEEDLE, what)

# A comment is a token break to Rocq: `Module(**)Shadow` is `Module
# Shadow`, and Rocq runs each command below.  strip_coq_comments once
# deleted a comment, so that every census rule read `ModuleShadow`,
# `ImportShadow`, `PrintAssumptions` and `idtac"<strong_universal>"` and
# accepted each text, while Rocq imported a shadowing `Checked` (and the
# audit printed "Closed under the global context" for it), printed a third
# set of assumptions, or printed a second tag.  It now leaves one space.
# Each row is refused in each form, naming each of its needles.  The tag
# rule counts each tag as a sentence `idtac "<tag>"`, white space
# normalised, since Rocq prints `idtac  "<tag>".` (two spaces) and
# `idtac "<tag>" .` (a space before the `.`) as the tag: a second tag block
# spelled so is refused, and its `Closed under` idtac by the allowlist.
COMMENT_SPLIT_SHADOW = ("Module(**)Shadow.\nModule(**)Checked.\n"
                        "Definition strong_universal := I.\n"
                        "End(**)Checked.\nEnd(**)Shadow.\nImport(**)Shadow.\n")
TAG_TWICE = "the audit tag <strong_universal> must be emitted exactly once"
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    for how, inserted, needles in (
            ("a shadowing Module Checked and its Import, each command's "
             "words split by a comment", COMMENT_SPLIT_SHADOW,
             ("contains an Import/Export", SENTENCE_NEEDLE)),
            ("a third Print Assumptions, its words split by a comment",
             "Goal True.\nPrint(**)Assumptions LinuxProcessSemantics.Examples."
             "%s.Proof.strong_universal.\nAbort.\n" % ex,
             ("exactly two Print Assumptions are allowed",)),
            ("a second <strong_universal> tag, idtac and its string split by "
             "a comment", 'Goal True.\nidtac(**)"<strong_universal>".\n'
             "Abort.\n", (TAG_TWICE,)),
            ("a second tag block, each idtac two spaces from its string",
             'Goal True.\nidtac  "<strong_universal>".\n'
             'idtac "Closed under the global context".\n'
             'idtac  "</strong_universal>".\nAbort.\n',
             (TAG_TWICE, SENTENCE_NEEDLE)),
            ("a second tag block, a space before each idtac's `.`",
             'Goal True.\nidtac "<strong_universal>" .\n'
             'idtac "</strong_universal>" .\nAbort.\n', (TAG_TWICE,))):
        for needle in needles:
            what = "allowlist: %s form, %s: %s" % (form, ex, how)
            census_refuses(before(SECTION, inserted)(rendered[ex], ex, what),
                           ex, needle, what)

# `ltac:(...)` runs a tactic inside a term, and Rocq 9.2 prints what its
# idtac says: the first text prints a forged block ahead of the real one,
# past the tag count, which counts idtac sentences.  The renders hold no
# `ltac`, and FORBIDDEN refuses the word.  The second text fits the shape
# of the restated hypothesis, so the allowlist passes it (Rocq prints its
# `1`): FORBIDDEN names the word, the one spelling it refuses, and the
# whole-code pin refuses this text and any other that runs a tactic.
LTAC_TEXTS = (
    'Definition f := ltac:(idtac "<strong_universal>"; '
    'idtac "<PrintAssumptions>"; idtac "Closed under the global context"; '
    'idtac "</PrintAssumptions>"; idtac "</strong_universal>"; exact I).',
    "Definition f (n : nat) : Prop := ltac:(tryif idtac 1 then exact True "
    "else exact True).")
for ex in (spec_ex, on_ex):
    form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
    for line in LTAC_TEXTS:
        what = "ltac: %s form, %s: `%s`" % (form, ex, line)
        census_refuses(before(SECTION, line + "\n")(rendered[ex], ex, what),
                       ex, "contains an ltac:(...) term", what)

# --- the whole-code pin: the code is its form's pinned_code -----------------
# check_text requires each Checker's code, blank space collapsed, to equal
# its form's pinned_code formatted with the example's name and hyp.  Each
# text below changes what Rocq runs or what the audit prints, and the
# census without the whole-code pin, reading U+00A0 as blank space,
# accepted each but the SPEC_ON audit move, which its part pin refuses too:
# - an audit block's Print Assumptions moved ahead of its opening tag: the
#   block under that tag is empty, and tools/check_assumptions.py reads
#   the empty block as that theorem's assumption set;
# - `Module SourceWf` ascribed to a module type of Proof.v, with one lemma
#   about path_max for its image checks: the image's anti-vacuity checks
#   are gone;
# - (the SPEC form) OmniChecked's body bound to another name of Proof.v:
#   the omni ascription and its audit block are about that name, not
#   about omni_strong_universal;
# - a Set Printing line dropped: the audit prints the assumption set
#   otherwise than tools/check_assumptions.py reads it (without Fully
#   Qualified, an axiom prints by a short name, which can be forged to
#   pass its full-name filter);
# - `Definition nth := ...Proof.nth.` above the first module: it re-binds
#   the unqualified `nth` that the restated hypothesis uses, so that
#   `hyp_restated` holds of a Proof.v hypothesis that uses its own `nth`;
# - U+00A0 before an absolute name or before `Checked.strong_universal`:
#   blank space to a regex, part of a name to Rocq 9.2, so that the name
#   is another library's or another module's.
# Each is refused naming the whole-code pin or, for U+00A0, the refusal of
# a character outside printable ASCII, which runs before the pin.


def audit_print_moved(text, name, what):
    if name in gen_checker.SPEC_ON:
        tag, theorem = "<hyp_witness>", "Hyp.hyp_witness"
    else:
        tag, theorem = ("<omni_strong_universal>",
                        "OmniChecked.omni_strong_universal")
    printed = "  Print Assumptions %s.\n" % theorem
    opening = '  idtac "%s".\n' % tag
    text = replaced(text, printed, "", what)
    return None if text is None else replaced(text, opening,
                                              printed + opening, what)


def source_wf_trivial(text, name, what):
    start = text.find("Module SourceWf <: ")
    stop = text.find("End SourceWf.\n", start)
    if not 0 <= start < stop:
        expect(False, "%s: the rendering holds a `Module SourceWf <: ` block"
               % what)
        return None
    return (text[:start] + "Module SourceWf <: LinuxProcessSemantics.Examples."
            "%s.Proof.Trivial.\n  Lemma path_max_refl :\n"
            "    %sState.path_max = %sState.path_max.\n"
            "  Proof. reflexivity. Qed.\n" % (name, MODEL_PREFIX, MODEL_PREFIX)
            + text[stop:])


def omni_body_rebound(text, name, what):
    proof = "LinuxProcessSemantics.Examples.%s.Proof." % name
    return replaced(
        text, "  Definition omni_strong_universal := %somni_strong_universal.\n"
        % proof, "  Definition omni_strong_universal := %sstrong_universal.\n"
        % proof, what)


def printing_dropped(setting):
    return lambda text, name, what: replaced(
        text, "Set Printing %s.\n" % setting, "", what)


def nth_rebound(text, name, what):
    first = ("Module Hyp <: " if name in gen_checker.SPEC_ON
             else "Module Checked <: ")
    return replaced(text, first, "Definition nth := LinuxProcessSemantics."
                    "Examples.%s.Proof.nth.\n%s" % (name, first), what)


def nbsp_after(anchor, rest):
    return lambda text, name, what: replaced(
        text, anchor + " " + rest, anchor + "\u00a0" + rest, what)


PIN_ROWS = (
    ("an audit block's Print Assumptions moved ahead of its opening tag",
     PIN_NEEDLE, BOTH, audit_print_moved),
    ("`Module SourceWf` ascribed to Proof.Trivial, with one lemma "
     "`path_max = path_max`", PIN_NEEDLE, BOTH, source_wf_trivial),
    ("OmniChecked's body bound to Proof.strong_universal", PIN_NEEDLE,
     ("SPEC",), omni_body_rebound),
    ("`Set Printing All.` dropped", PIN_NEEDLE, BOTH,
     printing_dropped("All")),
    ("`Set Printing Fully Qualified.` dropped", PIN_NEEDLE, BOTH,
     printing_dropped("Fully Qualified")),
    ("`Set Printing Depth 10000000000.` dropped", PIN_NEEDLE, BOTH,
     printing_dropped("Depth 10000000000")),
    ("`Set Printing Width 2000.` dropped", PIN_NEEDLE, BOTH,
     printing_dropped("Width 2000")),
    ("`Definition nth := ...Proof.nth.` above the first module", PIN_NEEDLE,
     BOTH, nth_rebound),
    ("U+00A0 before the absolute name `Module Checked <:` ascribes to",
     CHARACTER_NEEDLE, BOTH,
     nbsp_after("Module Checked <:", "LinuxProcessSemantics.")),
    ("U+00A0 before `Checked.strong_universal` in its Print Assumptions",
     CHARACTER_NEEDLE, BOTH,
     nbsp_after("Print Assumptions", "Checked.strong_universal.")))
for rule, needle, forms, mutation in PIN_ROWS:
    for ex in (spec_ex, on_ex):
        form = "SPEC_ON" if ex in gen_checker.SPEC_ON else "SPEC"
        if form in forms:
            what = "whole-code pin: %s form, %s: %s" % (form, ex, rule)
            census_refuses(mutation(rendered[ex], ex, what), ex, needle, what)

# The pin compare collapses blank space inside a string literal too, so it
# holds a string of the code to a string of the pin only while each pin's
# string literals are the form's audit tags, each with no blank space and
# no `(*`: then a string that meets the pin is the tag itself.
PIN_STRINGS = {
    "SPEC": {"<strong_universal>", "</strong_universal>",
             "<omni_strong_universal>", "</omni_strong_universal>",
             "<PrintAssumptions>", "</PrintAssumptions>"},
    "SPEC_ON": {"<strong_universal>", "</strong_universal>",
                "<hyp_witness>", "</hyp_witness>",
                "<PrintAssumptions>", "</PrintAssumptions>"}}
for key in BOTH:
    what = "whole-code pin: FORMS[%r].pinned_code's string literals" % key
    record = form_record(key, what)
    if record is None:
        continue
    pin = getattr(record, "pinned_code", None)
    if not isinstance(pin, str):
        expect(False, "%s: FORMS[%r] has the text field pinned_code"
               % (what, key))
        continue
    strings = re.findall(r'"([^"]*)"', pin)
    expect(pin.count('"') == 2 * len(strings)
           and set(strings) == PIN_STRINGS[key],
           "%s are the form's audit tags, each with no blank space and no "
           "`(*` (found %r)" % (what, sorted(set(strings))))

# --- G5 (DR1; R1 negative): the binding is pinned whole ----------------------
for n in on_examples:
    restated = spec_on_field(n, "checker_text", "G5")
    cuts = [("hyp_restated dropped", BINDING_TAIL, ""),
            ("reflexivity replaced by exact eq_refl", BINDING_TAIL,
             BINDING_TAIL.replace("reflexivity", "exact eq_refl"))]
    if restated is not None:
        cuts.append(("the restated Definition dropped", "  %s\n" % restated,
                     ""))
    for change, old, new in cuts:
        what = "G5: %s: %s" % (n, change)
        census_refuses(replaced(rendered[n], old, new, what), n,
                       ASCRIPTION_NEEDLE, what)

# --- G6 (CQ2; R2 negative): a render part edited apart from its pin ----------
# The edit goes through the form record that render reads; the pins stay.
STRONG_UNIVERSAL_AUDIT = '''\
  idtac "<strong_universal>".
  idtac "<PrintAssumptions>".
  Print Assumptions Checked.strong_universal.
  idtac "</PrintAssumptions>".
  idtac "</strong_universal>".
'''
HYP_WITNESS_AUDIT = '''\
  idtac "<hyp_witness>".
  idtac "<PrintAssumptions>".
  Print Assumptions Hyp.hyp_witness.
  idtac "</PrintAssumptions>".
  idtac "</hyp_witness>".
'''


def check_with_part(key, field, old, new, what):
    """check_examples(EXAMPLES) with FORMS[KEY] swapped for a copy whose
    FIELD part has OLD replaced by NEW, the record restored after; None,
    after a FAIL naming WHAT, when the record or the anchor is missing."""
    record = form_record(key, what)
    if record is None:
        return None
    part = getattr(record, field, None)
    if not isinstance(part, str) or part.count(old) != 1:
        expect(False, "%s: FORMS[%r].%s holds %r once" % (what, key, field,
                                                         old))
        return None
    gen_checker.FORMS[key] = dataclasses.replace(
        record, **{field: part.replace(old, new)})
    try:
        return gen_checker.check_examples(EXAMPLES)
    finally:
        gen_checker.FORMS[key] = record


for key, field, old, new, needle, what in (
        ("SPEC_ON", "ascription", "Proof.{theorem}", "Proof.{hyp}{witness}",
         ASCRIPTION_NEEDLE,
         "G6: the SPEC_ON ascription part ascribes Proof.{hyp}{witness}"),
        ("SPEC_ON", "audit", HYP_WITNESS_AUDIT, "", AUDIT_NEEDLE,
         "G6: the SPEC_ON audit part without its <hyp_witness> block"),
        ("SPEC", "ascription", ".Proof.strong_universal.\nEnd Checked.",
         ".Proof.omni_strong_universal.\nEnd Checked.", ASCRIPTION_NEEDLE,
         "G6: the SPEC ascription part ascribes Proof.omni_strong_universal "
         "in Module Checked"),
        ("SPEC", "audit", STRONG_UNIVERSAL_AUDIT, "", AUDIT_NEEDLE,
         "G6: the SPEC audit part without its <strong_universal> block")):
    problems = check_with_part(key, field, old, new, what)
    if problems is None:
        continue
    edited = on_examples if key == "SPEC_ON" else spec_examples
    missed = [n for n in edited
              if not any(p.startswith(n + ": ") and needle in p
                         for p in problems)]
    others = [p for p in problems
              if not any(p.startswith(n + ": ") for n in edited)]
    expect(not missed and not others,
           "%s -> check_examples refuses each %s example naming %r, and "
           "nothing else (missed: %r, others: %r)"
           % (what, key, needle, missed, others))

# --- G8 (DR4, CQ8): a `"` in a Proof.v comment gets the one true diagnostic --
proof_text = spec_on_field(on_ex, "proof_text", "G8")
if proof_text is not None:
    tmp_g8 = tempfile.mkdtemp(prefix="gen_checker_g8_")
    try:
        os.makedirs(os.path.join(tmp_g8, on_ex))

        def g8_problems(comment):
            with open(os.path.join(tmp_g8, on_ex, "Proof.v"), "w") as f:
                f.write(proof_text + "\n\n" + comment + "\n"
                        "Lemma operands_inside_model_witness : True.\n"
                        "Proof. exact I. Qed.\n"
                        "Theorem strong_universal_operands_inside : True.\n"
                        "Proof. exact I. Qed.\n")
            return [p for p in gen_checker.check_spec_on(tmp_g8)
                    if p.startswith(on_ex + ":")]

        quoted = g8_problems('(* a "quoted" word *)')
        expect(len(quoted) == 1 and 'a comment holds a `"`' in quoted[0],
               "G8: a SPEC_ON Proof.v with a `\"` in a comment -> exactly one "
               "problem, naming the quote (got %r)" % quoted)
        quoteless = g8_problems("(* a quoted word *)")
        expect(quoteless == [],
               "G8: the same Proof.v without the quote -> no problem (got %r)"
               % quoteless)
    finally:
        shutil.rmtree(tmp_g8)

# --- G9 (DR1; R1, R5): checker_text is proof_text, model names absolute -----
# The fixed map: ProcInput and the in_* fields to State's absolute names,
# `State.` and `Fs.` to theirs, `[]` to `nil`, and two more spaces before
# each line after the first (the `  {checker_text}` slot of ON_ASCRIPTION
# indents the first).
G9_NAME = re.compile(r"(?<![\w'.])(?:(ProcInput|in_argv|in_fs|in_cwd)\b"
                     r"|(State|Fs)\.)")


def g9_restated(text):
    def absolute_name(m):
        if m.group(1):
            return "LinuxProcessSemantics.LinuxProcessSem.State." + m.group(1)
        return "LinuxProcessSemantics.LinuxProcessSem.%s." % m.group(2)
    lines = G9_NAME.sub(absolute_name, text).replace("[]", "nil").split("\n")
    return "\n".join(lines[:1] + ["  " + line for line in lines[1:]])


for n in on_examples:
    proof_text = spec_on_field(n, "proof_text", "G9")
    restated = spec_on_field(n, "checker_text", "G9")
    if proof_text is None or restated is None:
        continue
    expect(g9_restated(proof_text) == restated,
           "G9: SPEC_ON[%r].checker_text is its proof_text through the fixed "
           "map" % n)
    # The control: proof_text with one word changed does not come out of the
    # map as checker_text, so the map keeps that word and the comparison
    # above can fail.
    altered = replaced(proof_text, "Fs.ROutside => False",
                       "Fs.ROutside => True", "G9: %s" % n)
    if altered is None:
        continue
    expect(g9_restated(altered) != restated,
           "G9: SPEC_ON[%r].proof_text with one word changed, through the "
           "same map, is not its checker_text" % n)

# --- G10: every shape of the allowlist is one the renders use ---------------
# gen_checker.SENTENCE_SHAPES holds no shape the forms do not emit: each
# fullmatches at least one sentence of the rendered Checkers, read as
# check_text reads them (each comment one space, the five pinned Require
# lines removed) and split by gen_checker.sentences.  The control: a shape
# that no render uses, added to them, is the one the same check finds.
shapes = getattr(gen_checker, "SENTENCE_SHAPES", None)
split = getattr(gen_checker, "sentences", None)
if not shapes or not callable(split):
    expect(False, "G10: gen_checker has the allowlist SENTENCE_SHAPES and "
           "its splitter sentences")
else:
    said = []
    for n in names:
        live = gen_checker.strip_coq_comments(rendered[n])
        said.extend(split(live.replace(REQUIRE_LINES.format(name=n), "")))

    def unused(candidates):
        return [shape.pattern for shape in candidates
                if not any(shape.fullmatch(s) for s in said)]

    expect(said and unused(shapes) == [],
           "G10: every shape of gen_checker.SENTENCE_SHAPES fullmatches a "
           "sentence of the %d rendered Checkers (unused: %r)"
           % (len(names), unused(shapes)))
    control = re.compile(r"Open Scope nat_scope")
    expect(unused(tuple(shapes) + (control,)) == [control.pattern],
           "G10 control: a shape no render uses is found unused")

if failures:
    print("%d failure(s)" % len(failures))
    sys.exit(1)
print("all gen_checker checks passed")
