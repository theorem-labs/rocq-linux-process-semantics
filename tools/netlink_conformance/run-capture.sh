#!/usr/bin/env bash
# run-capture.sh OUT.json [--netns-fixture] — take the netlink known answer
# on this machine's kernel (capture.py) and write it to OUT.json.
#
# capture.py needs `ip` (iproute2) for the known answer.  Where it is not on
# PATH and the machine is Debian or Ubuntu, this script fetches iproute2 and
# the libraries it links with into a temporary directory with `apt-get
# download`, which needs no root, and runs that copy.  Nothing is installed.
#
# With --netns-fixture the capture runs in a new user and network namespace
# (unshare -rn) that fixture.sh has given its interfaces, instead of in the
# machine's own.
set -euo pipefail

out=${1:?usage: run-capture.sh OUT.json [--netns-fixture]}
mode=${2:-}
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)

uname -a
cat /proc/version

if ! command -v ip >/dev/null 2>&1; then
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/lists/partial" "$tmp/cache/archives/partial"
  apt=(apt-get -q -o Dir::State::Lists="$tmp/lists" -o Dir::Cache="$tmp/cache"
       -o Debug::NoLocking=1 -o APT::Sandbox::User=)
  "${apt[@]}" update >/dev/null
  (cd "$tmp" && "${apt[@]}" download iproute2 libbpf1 libmnl0 libxtables12 \
      libcap2 libelf1t64 libtirpc3t64 libdb5.3t64 libgssapi-krb5-2 \
      libkrb5-3 libk5crypto3 libkrb5support0 libkeyutils1 >/dev/null)
  for deb in "$tmp"/*.deb; do dpkg-deb -x "$deb" "$tmp/root"; done
  export PATH="$tmp/root/usr/bin:$tmp/root/bin:$tmp/root/sbin:$PATH"
  export LD_LIBRARY_PATH="$tmp/root/usr/lib/x86_64-linux-gnu:$tmp/root/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi
command -v ip
ip -V

if [ "$mode" = --netns-fixture ]; then
  unshare -rn sh -c "sh '$here/fixture.sh' && python3 '$here/capture.py'" > "$out"
else
  python3 "$here/capture.py" > "$out"
fi
echo "wrote $out"
