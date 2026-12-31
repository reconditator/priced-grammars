# The tools with which this repository is validated, and nothing of the repository itself: a base system, Lean at the
# pinned version, and Python with the pinned packages. The repository is mounted when the container runs:
#
#   docker build -t priced-grammars .
#   docker run --rm -v "$PWD":/repo priced-grammars          # the quick validation; `full` after it for the long one
#
# validate.sh then works in the mounted folder: mathlib, the compiled library and every other file it makes lie there, in
# places that git ignores (.lake/, validation/). A second run compiles only what changed; without .lake/ it starts afresh.
#
# Requires BuildKit, the default builder (TARGETARCH and the script below).
#
# Everything version-relevant is pinned:
#   base image   -> the digest below (debian:trixie-slim as of 2026-12-18, whose Python is 3.13)
#   elan         -> ELAN_VERSION + sha256 of the release tarball (per arch)
#   Lean         -> lean-toolchain (leanprover/lean4:v4.33.0)
#   Python       -> python/requirements-lock.txt, every package at one version
#   mathlib etc. -> in the mounted folder: the exact revisions in lake-manifest.json; `lake update` is never run
FROM debian:trixie-slim@sha256:faa19aad47c2bab02ff384beff2e98af8a452d6a089015a639b502e123d48979

ARG ELAN_VERSION=v4.2.3
# sha256 of the elan release tarballs, verified 2026-07-20. A GitHub release
# asset is mutable; pinning the hash makes a swapped asset fail the build.
ARG ELAN_SHA256_amd64=df0b2b3a439961ffcbb3985214365ffe40f49bc871df04dff268c7d8e21ca8b2
ARG ELAN_SHA256_arm64=cb69af0803b04157bc30201c29c12fca882bb3ad8b43476b8d2d3064810bc3ac
# BuildKit sets TARGETARCH automatically; only amd64 and arm64 are supported.
ARG TARGETARCH

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl git python3 python3-venv \
    && rm -rf /var/lib/apt/lists/*

# Lean, installed by elan from the repository's own lean-toolchain; /opt/lean is that toolchain.
COPY lean-toolchain /opt/pinned/lean-toolchain
RUN set -eux; \
    case "$TARGETARCH" in \
        amd64) triple=x86_64-unknown-linux-gnu;  sha="$ELAN_SHA256_amd64" ;; \
        arm64) triple=aarch64-unknown-linux-gnu; sha="$ELAN_SHA256_arm64" ;; \
        *) echo "unsupported TARGETARCH: ${TARGETARCH:-<unset>}" >&2; exit 1 ;; \
    esac; \
    curl -fsSL -o /tmp/elan.tar.gz \
        "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-${triple}.tar.gz"; \
    echo "${sha}  /tmp/elan.tar.gz" | sha256sum -c -; \
    tar xzf /tmp/elan.tar.gz -C /tmp; \
    export ELAN_HOME=/opt/elan; \
    /tmp/elan-init -y --no-modify-path --default-toolchain none; \
    /opt/elan/bin/elan toolchain install "$(cat /opt/pinned/lean-toolchain)"; \
    ln -s /opt/elan/toolchains/* /opt/lean; \
    /opt/lean/bin/lean --version; \
    rm -f /tmp/elan.tar.gz /tmp/elan-init

# The Python packages, in an environment of their own.
COPY python/requirements-lock.txt /opt/pinned/requirements-lock.txt
RUN python3 -m venv /opt/venv \
    && /opt/venv/bin/pip install --no-cache-dir -r /opt/pinned/requirements-lock.txt

ENV PATH=/opt/lean/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
    PYTHON=/opt/venv/bin/python LANG=C.UTF-8

# The way in. It looks at what is mounted, becomes the user who owns that folder (so the files made there are theirs, and
# may be removed by them), and gives every program a home and a place for temporary files inside it.
COPY --chmod=755 <<'EOF' /usr/local/bin/enter
#!/bin/bash
set -u
fail() { echo "error: $*" >&2; exit 2; }
[ -f /repo/validate.sh ] || fail 'the repository is not mounted; in its folder: docker run --rm -v "$PWD":/repo priced-grammars'
for f in lean-toolchain python/requirements-lock.txt; do
    cmp -s "/repo/$f" "/opt/pinned/${f##*/}" || fail "this image was built from another $f; run again: docker build -t priced-grammars ."
done
W=/repo/.lake/container
export HOME=$W/home TMPDIR=$W/tmp XDG_CACHE_HOME=$W/cache MATHLIB_CACHE_DIR=$W/mathlib-download
as=()
if [ "$(id -u)" = 0 ]; then
    owner=$(stat -c %u /repo); group=$(stat -c %g /repo)
    [ "$owner" = 0 ] || as=(setpriv --reuid "$owner" --regid "$group" --clear-groups)
fi
${as[@]+"${as[@]}"} mkdir -p "$HOME" "$TMPDIR" "$XDG_CACHE_HOME" "$MATHLIB_CACHE_DIR" || fail "the mounted folder cannot be written to"
cd /repo
# In the background, so that Ctrl-C and `docker stop` end the run at once.
${as[@]+"${as[@]}"} bash /repo/validate.sh "$@" &
trap 'exit 130' INT TERM
wait $!
EOF

WORKDIR /repo
ENTRYPOINT ["/usr/local/bin/enter"]
CMD ["quick"]
