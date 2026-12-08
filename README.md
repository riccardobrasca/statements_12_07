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

The remaining 36 files have no counterpart in formal-conjectures that we could find.

### Serre uniformity

The two statements exclude CM curves in different ways. formal-conjectures asks that
$j(E)$ is not one of the thirteen rational CM $j$-invariants. Our statement asks that the
lattice $L$ with $g_2(L) = c_4/12$ and $g_3(L) = c_6/216$ has only integer multipliers: if
$\alpha L \subseteq L$ then $\alpha \in \mathbb{Z}$. Since $\mathbb{C}/L \cong E(\mathbb{C})$,
these $\alpha$ are the endomorphisms of $E$ over $\mathbb{C}$, so the condition says that
$E$ has no complex multiplication.

`Comparison/SerreUniformity.lean` proves that our statement gives the conclusion of
formal-conjectures (every additive automorphism of $E[p]$ is induced by a Galois
automorphism) for every curve over $\mathbb{Q}$ satisfying our condition and every prime
$p > 2^{2^{161}}$.

To obtain the formal-conjectures theorem one also needs that a curve over $\mathbb{Q}$
whose $j$-invariant is not in the list satisfies our condition. This is a classical
theorem: the $j$-invariant of a CM curve generates a field of degree the class number of
its endomorphism ring, so it is rational only in class number one, and there are exactly
thirteen imaginary quadratic orders of class number one (Baker, Heegner, Stark). See
D. A. Cox, *Primes of the Form $x^2 + ny^2$*, Wiley, §7 (orders of class number one) and
§11 ($j$-invariants and ring class fields), and J. H. Silverman, *Advanced Topics in the
Arithmetic of Elliptic Curves*, GTM 151, Springer, Appendix A §3, which lists the thirteen
$j$-invariants. It is not in Mathlib, so it appears as a hypothesis of
`serre_uniformity_of_cm_classification`.

So the formal-conjectures theorem does follow from ours mathematically, and what is
missing in Lean is only this classification. The variant of formal-conjectures with the
bound $37$ does not follow, since our bound is $2^{2^{161}}$.
