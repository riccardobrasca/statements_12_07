import FormalConjectures.Millennium.RiemannHypothesis
import Statements.ExtendedRiemannHypothesis

namespace Comparison.ERH

open NumberField Topology

universe u v

theorem absNorm_map_ringEquiv {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : 𝓞 K ≃+* 𝓞 L) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map e) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map e) e rfl).symm.toEquiv

theorem dedekindZeta_eq_of_ringEquiv {K : Type u} {L : Type v} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  funext s
  unfold dedekindZeta
  congr 1
  funext n
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv
    (RingOfIntegers.mapRingEquiv e).idealComapOrderIso.symm.toEquiv fun I => ?_)
  rw [RelIso.coe_fn_toEquiv, RingEquiv.idealComapOrderIso_symm_apply, absNorm_map_ringEquiv]

theorem extendedRiemannHypothesis_of_entire {K : Type u} [Field K] [NumberField K]
    (h : ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)) :
    ERH.ExtendedRiemannHypothesis K := by
  obtain ⟨Z₀, hdiff, heq, hzero⟩ := h
  rintro Z ⟨hZ, hZeq⟩ s hs0 hs1 hZs
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have han : AnalyticOnNhd ℂ (fun z => Z₀ z - (z - 1) * Z z) {1}ᶜ :=
    (hdiff.differentiableOn.sub ((differentiableOn_id.sub_const 1).mul hZ)).analyticOnNhd
      isOpen_compl_singleton
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hev : (fun z => Z₀ z - (z - 1) * Z z) =ᶠ[𝓝 2] 0 := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    simp [heq z hz, hZeq z hz]
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    simp at hs1
  have key := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn h2 hev hs
  simp only [Pi.zero_apply, hZs, mul_zero, sub_zero] at key
  exact hzero s hs0 key

theorem extended_riemann_hypothesis (h : _root_.ExtendedRiemannHypothesis.Statement) :
    type_of% @ERH.extended_riemann_hypothesis.{u} := by
  intro K _ _
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have : NumberField f.fieldRange := NumberField.of_ringEquiv K _ f.equivFieldRange.toRingEquiv
  obtain ⟨Z, h1, h2, h3⟩ := h f.fieldRange
  refine extendedRiemannHypothesis_of_entire ⟨Z, h1, fun s hs => ?_, h3⟩
  rw [h2 s hs, dedekindZeta_eq_of_ringEquiv f.equivFieldRange.toRingEquiv]

/--
info: 'Comparison.ERH.extended_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Comparison.ERH.extended_riemann_hypothesis

end Comparison.ERH
