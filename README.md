# statements_12_07

Lean 4 statements of 41 conjectures and effective results in number theory and
arithmetic geometry (abc, Szpiro, Vojta, Mordell, Bombieri–Lang, Zilber–Pink, the
Extended Riemann Hypothesis, Artin's conjecture, ...), together with a comparison
against [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

The statements come from
[this post by `__alpoge__` on X](https://x.com/__alpoge__/status/2130080183470411888);
the files in `Statements/` are unmodified.

Nothing in `Statements/` is proved: each file defines a proposition `Statement` and
ends with `theorem statement : Statement := sorry`.

## Building

```
lake exe cache get
lake build
```

The project uses Lean v4.33.1 and Mathlib v4.33.1, the versions pinned by
formal-conjectures, which is a dependency (commit `599cfdf`).

## Comparison with formal-conjectures

Each file in `Comparison/` takes one of our statements as a hypothesis and derives the
corresponding formal-conjectures theorem, stated as `type_of%` of that theorem. The
proofs use no `sorry`; each file checks its axioms with `#print axioms`.

| formal-conjectures | from | result |
|---|---|---|
| `ABC.abc`, `ABC.abc.variants.lt_constant_mul`, `ABC.abc.variants.quality` | `AbcInequalityRationals` | proved |
| `Erdos52.erdos_52` | `ErdosSzemeredi` | proved |
| `ERH.extended_riemann_hypothesis` | `ExtendedRiemannHypothesis` | proved |
| `Mathoverflow21003.mathoverflow_21003` | `FueterPolyaConjecture` | negation proved |
| `SerreUniformity.serre_uniformity` | `SerreUniformityQuestion` | proved under an extra hypothesis |

For Serre uniformity, formal-conjectures excludes CM curves by their $j$-invariant,
while our statement uses the endomorphisms of the period lattice. The extra hypothesis
is that a rational $j$-invariant outside the list of thirteen CM values implies our
condition, which is the classification of rational CM $j$-invariants.

The remaining 36 files have no counterpart in formal-conjectures that we could find.
