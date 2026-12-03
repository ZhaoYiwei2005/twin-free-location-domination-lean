import TwinFreeLocationDomination

/-!
# Kernel Axiom Audit

Verify that every main theorem and core lemma depends exclusively on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
-/

#print axioms TwinFreeLocationDomination.isTwinFree_iff_ne_neighborSet
#print axioms TwinFreeLocationDomination.card_add_one_le_of_minimal_separating
#print axioms TwinFreeLocationDomination.exists_dominating_half
#print axioms TwinFreeLocationDomination.MinLocCore.exists_S_need_locating
#print axioms TwinFreeLocationDomination.exists_locating_five_mul_card_le
#print axioms TwinFreeLocationDomination.five_mul_locatingNumber_le
#print axioms TwinFreeLocationDomination.exists_locatingDominating_five_mul_card_le
#print axioms TwinFreeLocationDomination.five_mul_locatingDominationNumber_le
#print axioms TwinFreeLocationDomination.locatingDominationNumber_le_three_fifths
#print axioms TwinFreeLocationDomination.five_mul_locatingDominationNumber_le_all_twinFree
