# Maintaining the artifact

This file is for the authors and anyone who rebuilds the artifact. Reviewers
need only [`README.md`](README.md).

## Building the Docker images

The `Dockerfile` builds on `linux/amd64` and `linux/arm64`. Its base images are
pinned by digest. It has three targets:

```sh
docker build --target ocaml -t enchor-ocaml .    # the OCaml implementation
docker build --target lean  -t enchor-lean  .    # the Lean formalization
docker build                -t enchor       .    # both, in one image
```

Building needs network access: it installs the OCaml packages with opam,
installs Lean with `elan`, and downloads the prebuilt Mathlib. Each build also
runs the full checks (`dune test`, `lake build`) and fails if they fail. The
Lean image keeps only the part of Mathlib that the development imports
(`docker/prune-lake.sh`, with the import closure computed by
`docker/lean-closure.lean`), and checks without network access that
`lake build` still succeeds.

`docker/package.sh` builds the `ocaml` and `lean` images for the host's
architecture and saves them as the tarballs used in
[Getting started](README.md#getting-started), in `dist/`, with their SHA-256 checksums:

```sh
docker/package.sh          # on an x86-64 machine: dist/enchor-{ocaml,lean}-amd64.tar.gz
docker/package.sh          # on an ARM64 machine:  dist/enchor-{ocaml,lean}-arm64.tar.gz
docker/package.sh arm64    # cross-build, if QEMU emulation is set up (slow)
```

`docker/source.sh` saves the committed source of the artifact, without
development files, as `dist/enchor-source.tar.gz`.

## License

The artifact is released under the MIT license, in [`LICENSE.md`](LICENSE.md).
The source archive contains it (`git archive` includes every committed file
not marked `export-ignore` in `.gitattributes`), and the `Dockerfile` copies
it next to `README.md` in both images (`/home/opam/enchor/LICENSE.md`).
`docker/source.sh` and `docker/package.sh` check this and fail if the file is
missing from the archive or from an image.

## Versions and sharing the tarballs

An artifact version is a git tag `artifact-v<VERSION>` on the commit the
artifact is built from, independent of the code's development on `main`: for
example `artifact-v1.0.0` for the version submitted for evaluation, a later
`artifact-v1.1.0` for one revised after the reviews, and release candidates
such as `artifact-v1.0.0-rc.1` for testing within the team. Each Zenodo version
corresponds to one tag.

`docker/upload.sh` (in the repository, not in the source archive) uploads the
tarballs in `dist/` to the GitLab project's package registry, as the package
`enchor-artifact` at the version of the tag on HEAD. Since each machine builds
only its own architecture, each one uploads its own tarballs, and they end up
in the same version:

```sh
git tag artifact-v1.0.0-rc.1 && git push origin artifact-v1.0.0-rc.1
export GITLAB_TOKEN=...     # personal access token with api scope
docker/package.sh && docker/upload.sh             # on an x86-64 machine
docker/package.sh && docker/upload.sh             # on an ARM64 machine, at the same tag
docker/source.sh && docker/upload.sh source       # on one of them
```

The script refuses to upload if the working tree has uncommitted changes, if
HEAD has no `artifact-v*` tag, if a tarball is older than HEAD's commit, or if
a checksum does not match. Uploading a file again to the same version keeps
both copies, so after a rebuild prefer a new tag.

The files are listed in the project under *Deploy → Package registry*. To
download one with a token:

```sh
curl --fail --header "PRIVATE-TOKEN: $GITLAB_TOKEN" -O \
  "https://git.uwaterloo.ca/api/v4/projects/m5jung%2Fchoreff/packages/generic/enchor-artifact/1.0.0-rc.1/enchor-ocaml-arm64.tar.gz"
```

## Pushing the images to Docker Hub

`docker/push.sh` (in the repository, not in the source archive) pushes the
images to Docker Hub as `nether0615/enchor-ocaml` and
`nether0615/enchor-lean` (set `DOCKER_NAMESPACE` for another account), at the
version of the `artifact-v*` tag on HEAD. Each machine pushes the images it
built under a tag for its architecture; then `join`, on either machine,
combines the two under the version's tag, which `docker pull` resolves to the
puller's architecture:

```sh
docker login -u nether0615    # password: a personal access token with Read & Write access
docker/package.sh && docker/push.sh        # on an x86-64 machine: <VERSION>-amd64
docker/package.sh && docker/push.sh        # on an ARM64 machine, at the same tag: <VERSION>-arm64
docker/push.sh join                        # on either one, after both: <VERSION>
docker/push.sh popl27                      # for the paper's final version only: popl27
```

`join` prints each image's digest (`nether0615/enchor-ocaml@sha256:…`).
Give reviewers the digests along with the version: a tag can be moved, a digest
cannot.

`popl27` is the tag that the README tells readers to pull: the version of the
artifact that accompanies the paper. `docker/push.sh popl27` points it at the
release on HEAD, after `join`. It refuses a release candidate, and does not
move an existing `popl27` unless `OVERWRITE=1`, so later releases of EnChor
leave the paper's version in place.

`join` also moves the `latest` tag, which `docker pull` uses when no tag is
given, to the version: always for a release, and for a release candidate
only with `LATEST=1` (`LATEST=1 docker/push.sh join`), for example to give
teammates the newest candidate before the first release. A candidate pushed
after a release thus does not replace the release as the default.

`package.sh` labels each image with the commit it was built from, and the
script refuses to push an image built from another commit, as well as
uncommitted changes and a HEAD without an `artifact-v*` tag. Pushing a release
candidate (a version with a `-`, such as `1.0.0-rc.1`) again moves its tags;
teammates then need to `docker pull` again. A release (`1.0.0`), once pushed,
is not overwritten unless `OVERWRITE=1`: tag a new version instead.

The repositories must be public for reviewers to pull them anonymously. Before
making them public, check that the paper's review no longer needs the authors
to stay anonymous: the images name them.
