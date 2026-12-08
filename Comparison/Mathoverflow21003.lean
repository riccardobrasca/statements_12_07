import FormalConjectures.Mathoverflow.«21003»
import Statements.FueterPolyaConjecture

namespace Comparison.Mathoverflow21003

theorem not_mathoverflow_21003 (h : FueterPolyaConjecture.Statement) :
    ¬ type_of% @Mathoverflow21003.mathoverflow_21003 := by
  rintro ⟨f, hf⟩
  exact h.2.1 f (hf.comp (finTwoArrowEquiv ℚ).symm.bijective)

/--
info: 'Comparison.Mathoverflow21003.not_mathoverflow_21003' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Comparison.Mathoverflow21003.not_mathoverflow_21003

end Comparison.Mathoverflow21003
