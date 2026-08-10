# Carry and Associator Decouple by Bidegree

**Won Chul Yang** — public edition v1.0 (2026)

DOI: [10.5281/zenodo.21869440](https://doi.org/10.5281/zenodo.21869440)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards).

Two results about the dual-rail carrier D4 (states UNK, FAL, TRU, CON;
Klein four-group V₄ of dual-rail symmetries):

1. **The socle differential.** Over R = 𝔽₂[V₄] = 𝔽₂[u,v]/(u²,v²), the
   resolved block W₂ = 𝔽₂{TRU, FAL} has one-dimensional socle
   ⟨TRU+FAL⟩; its socle sequence 0 → soc → W₂ → head → 0 is **nonsplit**,
   its connecting class in Ext¹_R(triv,triv) = H¹(V₄;𝔽₂) = 𝔽₂² is exactly
   the **resolved-face character (the carry)**, realized by the clean
   graded differential δ(TRU) = u·TRU = TRU+FAL of Loewy degree −1.
   The *class* (unary, internal) is carefully separated from the binary
   carry *map* W₂×W₂ → W₁ — a different arrow.
2. **The bidegree decoupling.** In any first-quadrant cohomological
   spectral sequence (d_r: E^{p,q} → E^{p+r,q−r+1}) — in particular the
   equivariant Hochschild spectral sequence E₂^{p,q} = H^p(V₄; HH^q(A))
   — a class at (1,0) admits **no differential in or out for any r ≥ 2**
   (index arithmetic, uniform in r), so the carry is a permanent cycle
   and non-boundary; and no single differential or zig-zag connects
   total degree 1 to total degree 3. The carry and every degree-three
   Hochschild/associator class are structurally decoupled.

Plus the correction of a tempting wrong explanation: "HH³ = 0 for the
characteristic-0 core" is a Maschke-semisimplicity artifact (over ℚ,
δ₂μ = −2Δ_μ with Δ_μ = ½[μ,μ] the Gerstenhaber curvature — a bar-complex
tautology), and it is causally irrelevant: differentials leaving the
q = 3 row land in total degree 4, never 1.

> The carry and the associator live two floors apart in a building whose
> staircases move one floor at a time; nothing connects them, whether or
> not the third floor is empty.

## Contents

```
paper/              the paper (md + LaTeX + PDF, complete proofs)
lean/bidegreesocle/ Lean 4 development (core only; no mathlib):
    Socle.lean        u = P−1, v = σP−1: nilpotency, block actions,
                      socle, δ(TRU) = TRU+FAL ≠ 0, nonsplitness witness,
                      the extension-cocycle values (the carry character)
    IndexNoGo.lean    the spectral-sequence index arithmetic for ALL
                      r ≥ 2 (integer arithmetic, not finite enumeration)
    H1.lean           Hom(V₄,𝔽₂) = 𝔽₂² classification
    axcheck.log       frozen per-theorem #print axioms audit
verification/       independent replays (Python, stdlib only) + frozen
                    outputs:
    replay_v4_cohomology_tower.py  minimal free resolution over
                                   𝔽₂[u,v]/(u²,v²): Betti 1,2,3,4,5;
                                   dim H¹ = 2; the symbolic all-r
                                   index argument
    replay_socle_delta.py          the 4×4 matrix layer: u²=v²=0,
                                   socle, δ ≠ 0, nonsplitness,
                                   class-vs-map exhibition
```

## Verification status

- **Lean**: core Lean 4 only (toolchain pinned v4.31.0), no
  `native_decide`, no `sorry`, no `axiom` declarations. 27 theorems:
  21 axiom-free, 6 with kernel axiom profile exactly
  `[propext, Quot.sound]`; no classical choice anywhere. See
  `lean/bidegreesocle/axcheck.log`.
- **Replays**: both scripts ALL PASS (frozen `*_RESULTS.out`); results
  agree with the programme-internal computations they reproduce.
- Every statement in the paper is proved in the text; the finite
  identities and the all-r index arithmetic are additionally
  kernel-checked. No certificate-level premises.

To rebuild the Lean layer:

```
cd lean/bidegreesocle
lake build
```

## Scope

D4 only. The A∞-completion classification of the carrier's
nonassociative sector products is open and not addressed. No
quantum-error-correction claims (forthcoming companion). The
negation-cost parameter of the companion releases is a complexity
*level*, not a cohomological degree.

## Companion releases

- *The Price of NOT on D4*:
  https://github.com/ycmath/price-of-not-on-d4
  (DOI: 10.5281/zenodo.21800033) — ν = dec on the resolved face.
- *The Cohomological Price of NOT*:
  https://github.com/ycmath/cohomological-price-of-not
  (DOI: 10.5281/zenodo.21775055) — dec as χ_σ-tower length.
- *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail
  Carrier*: https://github.com/ycmath/demorgan-degree-three-no-go
  (DOI: 10.5281/zenodo.21868976) — the degree-axis companion.
- *Exact Selector Counting on the Odd Flat Carrier*:
  https://github.com/ycmath/odd-flat-selector-count
  (DOI: 10.5281/zenodo.21868044).

## Authorship & provenance

Won Chul Yang, independent researcher. The mathematics is the author's,
developed inside the author's carrier programme. AI assistance (Anthropic
Claude family) was used for the machine-verification layer — the Lean 4
development, the replay scripts, and manuscript preparation — with the
Lean 4 kernel as the acceptance gate for that layer. Corrections are
invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
