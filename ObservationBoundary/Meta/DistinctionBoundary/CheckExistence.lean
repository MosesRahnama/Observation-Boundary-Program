import ObservationBoundary.Meta.DistinctionBoundary.UniqueCheck

/-!
# Existence of a correct equality check

`UniqueCheck` proves that two correct checks on one carrier agree. This module gives the condition
for existence. A correct check exists if and only if equality on the carrier is decidable.
-/

namespace ObservationBoundary.Meta.DistinctionBoundary.UniqueCheck

/-- A check exists if and only if equality on the carrier is decidable. -/
theorem exists_isCheck_iff {α : Type*} :
    (∃ c : α → α → Bool, IsCheck c) ↔ Nonempty (DecidableEq α) := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨fun a b => decidable_of_iff (c a b = true) ⟨h.sound a b, h.complete a b⟩⟩
  · rintro ⟨inst⟩
    exact ⟨fun a b => decide (a = b), decide_isCheck⟩

#print axioms exists_isCheck_iff

end ObservationBoundary.Meta.DistinctionBoundary.UniqueCheck
