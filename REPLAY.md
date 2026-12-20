# Replaying the computations

Each heading refers to a numbered computation in the [paper](paper/paper.pdf). Start in the repository root with Bash. The **89 full logs of record** are under [energy](certificates/energy/) and [notes](certificates/notes/). All seven computations were run in full with the sources here. The floating-point tests reject non-finite operands before taking extrema, comparing bounds or excluding boxes. The symbolic identities use exact arithmetic. The [historical returns](certificates/historical/) and the [short replay](samples/) are separate.

The [Lean theorem](lean/Pipeflow/Main.lean) takes the mathematical consequences of these tests as six hypotheses. The [index](README.md#formal-verification) gives their exact scope. [Kernel replay](lean/VERIFY.md) checks the deduction separately.

## Check the distribution

```bash
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
(
  cd certificates
  sha256sum -c --quiet SHA256SUMS
  python3 -B history.py
  sha256sum -c --quiet ../samples/sources.sha256
  python3 -Bu notes/results.py | diff -u notes/certificate-results.log -
)
```

These checks should be silent. The outer manifest covers the repository except itself, README.md and CITATION.cff. The latter two acquire the paper DOI on publication. The inner manifest covers all 246 other files in `certificates/` (6,342,748 bytes). The [source manifest](samples/sources.sha256) gives the hashes of the programs, source manifests and input partitions shared by the full and short runs.

The [inventory](certificates/notes/results.py) checks only the full records listed below. It verifies source manifests and log prefixes, root and tile coverage, direct input hashes in the second compact check, counts, completion and controls. It regenerates the [summary](certificates/notes/certificate-results.log) without repeating the interval calculations. The [provenance check](certificates/history.py) matches the preserved logs and shared inputs to the historical register. Its original source digests belong to the earlier programs.

## Preparation

Use Bash, Python 3 with mpmath and SymPy, GNU core utilities, awk, tar, curl and g++ with C++17 and x86-64-v3 support. The records used g++ 16.2.1, Python 3.14.10, mpmath 1.3.0 and SymPy 1.14.0. Use the supplied build scripts with `-O3 -march=x86-64-v3 -fno-math-errno -ffp-contract=off`. Use IEEE binary64, round to nearest with ties to even, gradual underflow, no fast math, no reassociation and no contraction. Keep subnormals enabled, including for inputs. Sections 9–11 give the rounding and remainder bounds. The second compact test has absolute allowances at very small moduli.

```bash
bash fetch-eigen.sh
N=$PWD/certificates/notes
out=$PWD/recomputed
mkdir "$out"
```

The script checks the [Eigen archive](https://gitlab.com/libeigen/eigen/-/archive/bc3b39870ecb690a623a3f49149a358b95c5781d/eigen-bc3b39870ecb690a623a3f49149a358b95c5781d.tar.gz) at commit `bc3b39870ecb690a623a3f49149a358b95c5781d` against SHA-256 `5f6557d1aca6e959a4b955c55f2935261fd30de59c0c79e35bc6d5cbe1de22d1`. For an existing download use `bash fetch-eigen.sh FILE.tar.gz`. It extracts the headers and MPL-2.0 licence to `certificates/inputs/eigen3/`. The full runs used this archive (version 5.0.1). Eigen proposes bases, preconditioners and weights. The interval code verifies the required inequalities.

Keep the input logs in place. The commands below write to a fresh directory. Run them in the same shell with the variables set above. Each wrapper verifies a source manifest before starting. The wall programs use `wall.sha256` and `part.sha256` for their two wrappers. The compact pair has `direct.sha256` and `guard.sha256`. Other manifests have the name of the wrapper with the suffix `.sha256`. The global checksum lists also cover the partition inputs and logs.

The compiled checks use [finite.hpp](certificates/notes/replay/finite.hpp). A non-finite operand in a bound terminates the process with status 70, including in a trial subject to further subdivision. A deliberately singular compact control may be refused immediately if it proposes a non-finite inverse. The energy and tiling programs raise an arithmetic error on non-finite interval endpoints. An arithmetic error cannot certify an excluded box. In `notes/replay/forms.py` the generator checks each occurrence of a numerical constant, including divisors. Non-dyadic constants require interval enclosures. The interpolation coefficients are fixed binary64 data.

## Short replay and provenance

Run `bash sample.sh` after fetching Eigen. It copies only sources, manifests and inputs to a new `trial/` and refuses to overwrite it. Compare `trial/sources.sha256` with [the sample manifest](samples/sources.sha256). The twelve logs in [samples](samples/) were regenerated on a fresh copy. Compare counts and verdicts. Timings, hashes of newly timed logs, proposed bases and subdivisions can change.

| Computation | Regenerated logs | Coverage and controls |
|---|---|---|
| 2.1 | `energy.log`, `energy-drop.log` | Order 10, 25 accepted subintervals. Removing interval 0 loses only point coverage, has no arithmetic failures and exits 1. |
| 3.1 | `zero.log` | Stride 10001, 18 leaves across four roots. The unchanged point passes and both mutations fail. |
| 6.1 | `tiles.log`, `drop.log` | Order 35 excluded in nine cells, zero holes. Removing tile 3 at order 1 gives one hole and exit 2. |
| 6.2 | `direct.log`, `guard.log` | Identifiers 0 through 36000 in steps of 6000. Seven tiles, 11 leaves, six extra splits, 23 verifier calls, zero failures. Both controls and the absolute floor test pass. |
| 7.1 | `core.log` | Stride 211, 22 checked leaves and rejection controls. |
| 7.2 | `identities.log`, `derivative.log` | All 78 identities and three rejections. Derivative controls and all 83 starting boxes with an 80-call cap per box. The cap leaves 61 of the 83 roots incomplete and gives the expected exit 2. |
| 7.3 | `wall.log` | Stride 15001 on each of the 13 roots, 38 leaves, six excluded and 32 sign tests, with rejection controls. |

[finite-controls.sh](finite-controls.sh) produces `finite.log`. Five C++ checks inject NaN or infinity into two-argument extrema, a list maximum, a matrix or a scalar bound. Each must report `FAIL non-finite operand` and exit 70. An infinite tiling endpoint and an unbounded energy interval must each raise the specified arithmetic error and exit 1.

A sample marker, nonunit stride or incomplete return cannot certify a full cover. The supplied trees determine proposed splits. The verifiers must visit both children and justify every terminal decision, including exclusions. Headers of the partition logs identify the programs and settings that produced the trees. The replay reads the tree structure and rechecks the leaves with its own programs. For example, `n0-real/real.log`, `contour/core/sections.log` and `contour/joint/cap1tight.log` record orders 22, 15 and 15. The replay uses degrees 24, 17 and 16. The historical generator paths in these input headers are descriptive. The proof uses the new checks of the leaves. The joint template `contour/joint/cert.cpp` supplies formulas through `contour/low/make.py` and `replay/forms.py`. Its include directives are unused. The second compact verifier is generated from `compact-plane/verify.cpp`. Neither template is compiled on its own.

## Computation 2.1 · Energy determinant

In `certificates/energy/`, `n1.boxes` through `n10.boxes` give the 125 point and 206 line intervals. The matching `n*.log` files are the final JSON records of the partition calculation. Counts of failed proposals in those inputs do not enter the proof. The independent checker `check_energy.py` fixes the claim parameters, tests exact coverage, and encloses the determinant with 128-bit mpmath intervals.

```bash
(
  cd certificates/energy
  for i in {1..10}; do
    bash check.sh "$out/check$i.log" "$i"
  done
)
```

The decisive final lines of `certificates/energy/check1.log` through `check10.log` have `coverage_point`, `coverage_line`, `j01_bound` and `ok` all true and empty `fails` and `problems`. The accepted counts in order are 2719, 1532, 945, 576, 351, 204, 132, 79, 46 and 25 (6609 total).

All paths in the remaining sections are relative to `$N`.

## Computation 3.1 · Axisymmetric integral

```bash
(cd "$N/replay" && bash zero.sh "$out/zero.log")
```

`replay/axisymmetric.cpp` reads the four trees in `n0-real/real.log`. It integrates the forced equation and uses a bilinear concomitant without conjugation. The check at the unchanged point prints `unchanged control passed` before the rejection tests. In `replay/zero.log` require `stride 1` and the four cumulative checked counts 32768, 56201, 117853 and 176982. The last three lines are `control 1 rejected`, `control 2 rejected` and `== done`.

## Computation 6.1 · Compact tiling

```bash
(cd "$N/wall-scalar" && bash check/tile.sh "$out/tiling.log")
```

`wall-scalar/tiling.py` uses `check/tiles.txt.gz`, exact Bessel sign checks and mpmath intervals at 30 decimal places. In `wall-scalar/check/tiling.log`, the 35 complete tests each end in `HOLES 0` and account for 37554 boxes. Only the subsequent deleted-box test reports `HOLES 1`, followed by the location and `== done`.

## Computation 6.2 · Separation at the fixed match

```bash
(
  cd "$N/compact-plane"
  for i in {0..15}; do
    bash direct.sh "$out/direct$i.log" "$i" 16
    bash guard.sh "$out/guard$i.log" "$out/direct$i.log" "$i" 16
  done
  python3 -B collect.py --directory "$out"
)
```

`input.py` reads the binary endpoints of the tiling of 6.1. The records are `compact-plane/direct0.log` through `direct15.log` and `guard0.log` through `guard15.log`. Program `direct.cpp` tests the six-column matrix. Program `feed.py` passes split directions to the verifier built from `verify.cpp` by `guarded.py` and `guard-build.sh`. It tests the projected three-column matrix. The second program must use the newly written direct tree of the same partition. Require a matching partition and input digest, `controls refused`, `FAIL 0` and `== done` in each pair, with `absolute floor passed` in each guard log.

| Partition | Tiles | Direct leaves | Further splits | Guard calls |
|---:|---:|---:|---:|---:|
|0|2348|5545|1805|9155|
|1|2348|5579|1669|8917|
|2|2347|5561|1720|9001|
|3|2347|5559|1767|9093|
|4|2347|5439|1833|9105|
|5|2347|5638|1714|9066|
|6|2347|5654|1765|9184|
|7|2347|5593|1821|9235|
|8|2347|5392|1699|8790|
|9|2347|5629|1750|9129|
|10|2347|5635|1790|9215|
|11|2347|5636|1761|9158|
|12|2347|5560|1783|9126|
|13|2347|5557|1784|9125|
|14|2347|5476|1696|8868|
|15|2347|5521|1750|9021|

The 16 pairs cover 37,554 tiles. The second verifier starts from 88,974 direct leaves and makes 28,107 further splits, for 145,188 calls. The collector must end with `All 37554 compact boxes accounted for.`

## Computation 7.1 · Regular plane

```bash
(cd "$N/replay" && bash core.sh "$out/core.log")
```

`replay/core.cpp` uses `contour/core/sections.log` and `contour/low/axis.log`. In `replay/core.log` the 24 ordinary and three smaller-join faces have equal cumulative leaf and checked counts. The last has `leaves 4469 checked 4469 calls 4469 extra 0`, followed by `controls refused` and `== done`.

## Computation 7.2 · Strict derivative on pieces of positive length

```bash
(cd "$N/contour" && bash identities.sh "$out/identities.log")
(cd "$N/replay" && bash derivative.sh "$out/derivative.log")
```

`contour/identities.py` compares the transformed generator rows after the cancellations in Section 12.1, including formal slow-block products, as Laurent polynomials in SymPy. The reduction, parameter substitutions, weight derivatives, matching and coverage are proved in the paper. The comparison does not differentiate the whole form. The inputs are in `contour/outer`, `core`, `joint` and `low`, listed in `contour/identities.sha256`. Require two groups of 12 and three of 18 row identities, three `control rejected` lines and `== done` in `contour/identities.log`.

`replay/forms.py` generates the coefficient header from the files in `replay/derivative.sha256`. Program `replay/derivative.cpp` shares these coefficient formulas and makes its own subdivision. The second segment is used only if the match is strictly beyond the join. The two interval controls reverse a fast sign and the slow cross term. In `replay/derivative.log` require `controls refused`, all 83 root lines ending in `OK`, then `== complete 83` and `== done`. The totals are 60619 positive and 456 boxes excluded by necessary constraints. Each root has `calls = 2*(pass + skip) - 1`.

## Computation 7.3 · Wall plane

```bash
(
  cd "$N/replay"
  bash wall.sh "$out/small-neg.log" neg-ray neg-cap
  for spec in pos-ray:2 pos-cap:3 rayneg:2 capneg:5 cap1tight:2 cap2:2 cap3:1 caphigh:6 capmid:7 raylow:6 rayhigh:5; do
    key=${spec%:*}
    m=${spec#*:}
    for ((i=0; i<m; i++)); do
      bash part.sh "$out/$key-$i.log" "$key" "$i" "$m"
    done
  done
)
```

`replay/wall.cpp` uses `contour/low/coeff.hpp` and the trees in `contour/low/{negative,raywall,cap}.log` for the smaller join. The other trees are the like-named logs in `contour/joint/`. The key `cap1tight` denotes the ordinary positive cap at order one with 0.866 ≤ ξ ≤ 2. Both mutations use the same ordinary positive ray point for every root. The first two roots share `replay/small-neg.log`. Each other root has records `replay/ROOT-i.log` for all zero-based residues i modulo the number of parts below. Require `stride 1 part i of m`, the full root size in `leaves`, the size of that residue class in `checked`, `extra 0`, `controls refused` and `== done` per root and part, then `== complete` per log. The inventory compares these counts with the input trees. The column `empty` counts exclusions. Each remaining leaf requires one sign test.

| Root | Parts | Leaves checked | Empty |
|---|---:|---:|---:|
|neg-ray|1|966|2|
|neg-cap|1|638|20|
|pos-ray|2|20222|66|
|pos-cap|3|25146|190|
|rayneg|2|13767|641|
|capneg|5|49489|2782|
|cap1tight|2|15480|170|
|cap2|2|16116|147|
|cap3|1|5675|166|
|caphigh|6|63064|1421|
|capmid|7|89492|978|
|raylow|6|82547|7000|
|rayhigh|5|65589|200|

Of the 448191 leaves, necessary inequalities exclude 13783. Strict negativity on the wall plane is checked on the other 434408.
