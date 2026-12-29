# Nearly All Holes in the Lightly Doped Hubbard Model Gather in One Nearly Round Drop at Every Fixed Strong Repulsion U

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SQGGV.HMGXZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25755064  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25601415

## Abstract

We consider the ground states of the Hubbard model with nearest-neighbor hopping on the square and on the simple cubic lattice, with h fewer electrons than sites. We say that there are h holes. In a companion paper we proved that for every fixed large repulsion U the energy per site is exactly linear in the density of holes on an interval that begins at zero. So a lightly doped system is in equilibrium between the undoped phase and a phase that is rich in holes. Here we show where the second phase is: nearly all holes lie in one region, which is nearly a ball, and they fill it with a nearly constant density. The holes change the energy by the exact slope times h, plus the energy of the surface of this ball, up to a small fraction of the latter. For every prescribed accuracy U and h have to be large enough, but U does not depend on h or on the size of the system. So the result holds in the thermodynamic limit at a fixed repulsion and a fixed small density of holes, where before a single region was known only for U → ∞ at a fixed number of holes. The main difficulty is that all errors must be small compared with the surface of the drop. In the interior and in the surroundings of the drop we therefore never calculate an energy. We compare with the true ground states of the two phases.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/tree/main/lean

The [Lean project](lean/README.md) contains the energy, concentration and thermodynamic results for the square and simple cubic lattices. Each of the three main theorems takes two published results in Euclidean geometry as explicit hypotheses. They are the quantitative isoperimetric inequality of Fusco, Maggi and Pratelli and the tangent and density theorem of De Giorgi. No custom axioms are declared in the proof.

The [claim map](lean/CLAIM_MAP.tsv) identifies the Lean declaration and hypotheses for each numbered result in version 2 (numbering unchanged from version 1). The guide linked from the Lean project explains the constructions, including the finite probability law for the auxiliary spin labels in Propositions 3.4 and 5.2.

The [license](LICENSE) and [notices](NOTICE) describe the terms for the new and previously released material.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-one-nearly-round-drop/

## Contents

- `paper/hubbard_model_one_nearly_round_drop_v2.pdf`: the paper (v2, 31 pages).
- `paper/hubbard_model_one_nearly_round_drop_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean proof and documentation (`lean/`, `third_party/`): Copyright (C) Dave Goel 2026–now. All rights reserved. This reservation applies to new work and documentation. Earlier grants remain in force, including Apache-2.0 for files and portions from revisions `595efa3b`, `11fdc534` and `352255de` and the credited third-party material. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 13:20:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981438** (`2026-12-24 13:53:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 13:27:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982177** (`2026-12-29 13:44:29 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (4,595 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 12:52:40 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 12:52 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
