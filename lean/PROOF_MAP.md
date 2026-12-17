# Theorem and source map

The public build preserves the original S1-E and S0.16 source bytes. Each name below is in namespace `QpcMulti`. These are theorems in a concrete coordinate model of quadratic orders, not merely tests of an abstract inequality.

| Preprint result | Lean declaration(s) | Source |
|---|---|---|
| Split upper bound | `concrete_split_upper` | [SplitUpper](QpcMulti/SplitUpper.lean) |
| Fixed split maximum, positive conductor valuation | `split_exact_maximum_fixed` | [UniversalAttainment](QpcMulti/UniversalAttainment.lean) |
| Split zero-conductor boundary | `split_exact_maximum_zero` | [UniversalAttainment](QpcMulti/UniversalAttainment.lean) |
| Exact split extremizer iff | `split_extremizer_characterization_s16`, `splitStructuralS16` | [SplitCoordinateClosureS16](QpcMulti/SplitCoordinateClosureS16.lean) |
| Overall aggregate lower bound and attainment | `split_extremizer_aggregate_lower_s16`, `split_extremizer_aggregate_attained_s16` | [SplitCoordinateClosureS16](QpcMulti/SplitCoordinateClosureS16.lean) |
| Mixed aggregate lower bound and attainment | `mixed_extremizer_total_norm_lower_s16`, `mixed_extremizer_total_norm_attained_s16` | [SplitCoordinateClosureS16](QpcMulti/SplitCoordinateClosureS16.lean) |
| Homogeneous threshold | `homogeneous_actual_extremizer_iff_s16` | [SplitCoordinateClosureS16](QpcMulti/SplitCoordinateClosureS16.lean) |
| Mixed exact-depth construction | `mixed_split_attainment_s15` | [SplitMixedAttainmentS15](QpcMulti/SplitMixedAttainmentS15.lean) |
| Nonsplit bounds | `concrete_inert_nonsplit_upper`, `concrete_ramified_nonsplit_upper` | [NonsplitUpper](QpcMulti/NonsplitUpper.lean) |
| Inert positive-conductor attainment | `inert_singular_exact_maximum` | [InertSingularAttainment](QpcMulti/InertSingularAttainment.lean) |
| Ramified positive-conductor attainment | `ramified_singular_exact_maximum` | [RamifiedSingularAttainment](QpcMulti/RamifiedSingularAttainment.lean) |

Common conditions include prime p, f>=1, conductor valuation h, nonzero locally primitive factors and nonzero norms. Split uses a supplied root and unit discriminant; inert and ramified use their explicit coordinate predicates, with local maximality in the ramified case. Equality classification and both sharp aggregate minima are asserted for m>=3,h>=1. The overall lower bound also holds for m=2; the sharp aggregate table for m=2 is not asserted. Read the exact signatures and witness structures, not just this summary.

The preprint's full intrinsic interpretation, standalone maximal-order benchmark lemma, induction remark and arbitrary-target gap proof are conventional mathematical arguments; no separate identical machine-checked declarations are claimed. The partial intrinsic development is not part of this public source bundle.
