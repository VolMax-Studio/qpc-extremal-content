# Verification evidence and scope

## Frozen predecessor evidence (not a new public-package build)

- Foundation S1-E: commit `331bb5aaeae3f30de47a63f5462b8fbc25fb5446`.
- S0.16: manifest SHA-256 `056d4c54e6c350d042f08df414f12a2c3e7fa821e32aff9c98ab45ebaca7a47d`.
- Prior author-side `lake build`, sharpness controls and independent AI R5 review passed in the stated coordinate scope, with limitations.
- Prior production-module axiom sweep: 673 constants checked, zero with nonstandard axioms.
- Manuscript M-R2: mathematical content ACCEPT_WITH_CONDITIONS; 28 coordinate signature checks and 2 matching axiom-output blocks independently replayed; no intrinsic replay, originality determination or human peer review.
- Public proof source files were copied byte-for-byte from these frozen predecessors; source digests are recorded in SOURCE_PROVENANCE.json.

## Public packaging

The unified Lake configuration pins Mathlib and all transitive revisions from the existing Mathlib manifest. External dependencies are not redistributed. The public workflow and verify.sh compile the original modules and execute the original S0.16 signature, sharpness and axiom checks plus an additional explicit declaration/witness print file. The public-package build is a distinct verification obligation; consult the Actions run for its actual result. No earlier receipt is substituted for a new run.

The original manuscript's statement that a public companion was not provided described its initial release. This repository now supplies the coordinate proof artifact separately. No claim of full intrinsic formalization, peer-reviewed publication, or historical novelty is made.
