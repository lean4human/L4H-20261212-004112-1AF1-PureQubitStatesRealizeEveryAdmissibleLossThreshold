import Target
import Counting

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let N : ℕ := 6 * 2^32 + 3
  obtain ⟨ψ, hnorm, _, hone, htwo⟩ := h N 1 (by decide) (by decide)
  have hn : ψ ≠ 0 := by
    intro he
    simp [he] at hnorm
  let D : Finset (Fin N) := {0,1}
  have hd : D.card = 2 := Finset.card_pair (by decide)
  obtain ⟨I, iI, neI, f, w, hi, hs, ht⟩ := Loss.initial_support D ψ hd (htwo D hd) hn
  have hv : 6 * 2^32 + 2 < Fintype.card (Fin N) := by rw [Fintype.card_fin]; decide
  obtain ⟨a,ha⟩ := Loss.merged w D hd hi hv ψ f hs ht htwo
  exact hone {a} (Finset.card_singleton _) ha
