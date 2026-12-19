import Restore

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

open Function
variable {V : Type} [DecidableEq V] [Fintype V]

abbrev LeftAt (J : Finset V) := {v : V // v ∉ J}
def restrictAt (J : Finset V) (x : V → Bit) : LeftAt J → Bit := fun v => x v
def replaceAt (J : Finset V) (z : J → Bit) (x : V → Bit) :=
  joinLocal J z (restrictAt J x)
def slice (J : Finset V) (ψ : Wave V) (z : J → Bit) : Wave V :=
  fun x => ψ (replaceAt J z x)
def reduced (J : Finset V) (ψ : Wave V) :=
  partialTraceLocal (rankOneDensity ψ) J

omit [Fintype V] in
theorem restrict_update (J : Finset V) (x : V → Bit) (t : V) (ht : t ∉ J) (i : Bit) :
    restrictAt J (update x t i) = update (restrictAt J x) ⟨t,ht⟩ i := by
  ext s
  by_cases h : s = ⟨t,ht⟩
  · subst s
    simp [restrictAt]
  · have hn : s.val ≠ t := fun e => h (Subtype.ext e)
    simp [restrictAt, update_of_ne h, update_of_ne hn]

omit [Fintype V] in
theorem raised_line (J : Finset V) (f : Wave (LeftAt J)) (t : V) (ht : t ∉ J)
    (u : Spin) (hf : line f ⟨t,ht⟩ u) :
    line (fun x => f (restrictAt J x)) t u := by
  intro x i j
  dsimp only
  rw [restrict_update _ _ _ ht, restrict_update _ _ _ ht]
  exact hf _ _ _

theorem reduce_eq (J : Finset V) (ψ : Wave V) (x y : V → Bit) :
    reduced J ψ (restrictAt J x) (restrictAt J y) = mix (slice J ψ) x y := rfl

def lifted (J : Finset V) (u : LeftAt J → Spin) (v : V) : Spin :=
  if h : v ∈ J then fun _ => 1 else u ⟨v,h⟩

theorem initial_support (D : Finset V) (ψ : Wave V) (hD : D.card = 2)
    (h : IsFullySeparableLocal (reduced D ψ)) (hn : ψ ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : I → Wave V) (w : I → V → Spin),
      Fintype.card I ≤ 4 ∧ (∀ x, ψ x = ∑ i, f i x) ∧
      ∀ i t, t ∉ D → overlap (w i t) (w i t) = 1 ∧ line (f i) t (w i t) := by
  obtain ⟨K, iK, c, u, hu, _, he⟩ := sep_ensemble h
  let P (k) (x : V → Bit) := atom (c k) (u k) (restrictAt D x)
  have he' (x y) : mix (slice D ψ) x y = mix P x y := he _ _
  obtain ⟨I,iI,a,r,hi,hr⟩ := small_support he'
  let f (i : I) (x : V → Bit) := r (fun j => x j) i * P (a i) x
  have hf (x) : ψ x = ∑ i, f i x := by
    have eq : replaceAt D (fun j => x j) x = x := by
      ext t
      simp [replaceAt, joinLocal, restrictAt]
    exact (congrArg ψ eq.symm).trans (hr (fun j => x j) x)
  have ini : Nonempty I := by
    by_contra h0
    have : IsEmpty I := not_nonempty_iff.mp h0
    exact hn (by ext x; simp [hf])
  refine ⟨I,iI,ini,f,fun i => lifted D (u (a i)), ?_, hf, ?_⟩
  · simpa [Fintype.card_fun, Bit, hD] using hi
  intro i t ht
  simp only [lifted, dite_eq_right ht]
  refine ⟨hu _ _, ?_⟩
  have hp : line (P (a i)) t (u (a i) ⟨t,ht⟩) :=
    raised_line D _ _ ht _ (line_atom _ _ _)
  intro x l j
  have hkeep (b) : (fun s : D => (update x t b) s.val) = (fun s => x s.val) := by
    funext s
    exact update_of_ne (fun e : s.val = t => ht (e ▸ s.property)) _ _
  unfold f
  rw [hkeep, hkeep, mul_assoc, mul_assoc, hp x l j]

def pairIndex (a b : V) (hab : a ≠ b) : (Bit × Bit) ≃ (({a,b} : Finset V) → Bit) where
  toFun z i := if i.val = a then z.1 else z.2
  invFun f := (f ⟨a,by simp⟩, f ⟨b,by simp⟩)
  left_inv z := by simp [Ne.symm hab]
  right_inv f := by
    ext i
    rcases i with ⟨i,h⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl <;> simp [Ne.symm hab]

def pairSlice (a b : V) (ψ : Wave V) (z : Bit × Bit) (x : V → Bit) :=
  ψ (update (update x a z.1) b z.2)

theorem two_eq (a b : V) (hab : a ≠ b) (ψ : Wave V) (x y : V → Bit) :
    reduced {a,b} ψ (restrictAt {a,b} x) (restrictAt {a,b} y) = mix (pairSlice a b ψ) x y := by
  have eq (z : Bit × Bit) (r : V → Bit) :
      replaceAt {a,b} (pairIndex a b hab z) r = update (update r a z.1) b z.2 := by
    ext t
    by_cases h : t = a
    · subst t
      simp [replaceAt, joinLocal, pairIndex, update_of_ne hab]
    by_cases h' : t = b
    · subst t
      simp [replaceAt, joinLocal, pairIndex, Ne.symm hab]
    simp [replaceAt, joinLocal, restrictAt, h, h']
  rw [reduce_eq, mix, ← (pairIndex a b hab).sum_comp]
  simp only [slice, eq, mix, pairSlice]

theorem one_eq (a : V) (ψ : Wave V) (x y : V → Bit) :
    reduced {a} ψ (restrictAt {a} x) (restrictAt {a} y) =
      mix (fun i z => ψ (update z a i)) x y := by
  let e : Bit ≃ (({a} : Finset V) → Bit) :=
    { toFun := fun i _ => i
      invFun := fun z => z ⟨a, by simp⟩
      left_inv := fun i => rfl
      right_inv := by
        intro z
        ext i
        obtain ⟨i,hi⟩ := i
        obtain rfl := mem_singleton.mp hi
        rfl }
  have eq (i : Bit) (r : V → Bit) : replaceAt {a} (e i) r = update r a i := by
    ext t
    by_cases h : t = a
    · subst t
      simp [replaceAt, joinLocal, e]
    simp [replaceAt, joinLocal, restrictAt, h]
  rw [reduce_eq, mix, ← e.sum_comp]
  simp only [slice, eq, mix]

theorem atom_lift (J : Finset V) (c : ℂ) (u : LeftAt J → Spin) (x : V → Bit) :
    atom c (lifted J u) x = atom c u (restrictAt J x) := by
  have eq (t) : lifted J u t (x t) =
      if h : t ∈ J then (1 : ℂ) else u ⟨t,h⟩ (x t) := by
    unfold lifted
    split <;> rfl
  simp only [atom, eq, Fintype.prod_dite (p := fun t => t ∈ J)
    (fun _ _ => (1 : ℂ)) (fun t h => u ⟨t,h⟩ (x t)), prod_const_one, one_mul]
  rfl

def putBack (a b : V) (v : Spin) (u : LeftAt {a,b} → Spin) (i : LeftAt {a}) : Spin :=
  if h : i.val = b then v else u ⟨i.val, by
    have hi := i.property
    simp only [mem_singleton] at hi
    simp [hi,h]⟩

theorem putBack_atom (a b : V) (hab : a ≠ b) (v : Spin) (u : LeftAt {a,b} → Spin)
    (c : ℂ) (x : V → Bit) :
    atom c (putBack a b v u) (restrictAt {a} x) =
      v (x b) * atom c u (restrictAt {a,b} x) := by
  rw [← atom_lift, ← atom_lift, atom, atom]
  have eq (i) (hi : i ∈ univ.erase b) :
      lifted {a} (putBack a b v u) i (x i) = lifted {a,b} u i (x i) := by
    have h := (mem_erase.mp hi).1
    by_cases e : i = a
    · subst i
      simp [lifted]
    simp [lifted, putBack, h, e]
  rw [← mul_prod_erase _ _ (mem_univ b), ← mul_prod_erase _ (fun i => lifted {a,b} u i (x i))
    (mem_univ b), prod_congr rfl eq]
  simp [lifted, putBack, Ne.symm hab, mul_left_comm]

theorem rebuild (a b : V) (hab : a ≠ b) (ψ : Wave V) {K : Type} [Fintype K]
    (c : K → ℂ) (u : K → LeftAt {a,b} → Spin) (v : K → Spin)
    (hu : ∀ k t, overlap (u k t) (u k t) = 1) (hv : ∀ k, overlap (v k) (v k) = 1)
    (hc : ∑ k, Complex.normSq (c k) = 1)
    (he : ∀ x y, mix (fun i z => ψ (update z a i)) x y =
      mix (fun k z => v k (z b) * atom (c k) (u k) (restrictAt {a,b} z)) x y) :
    IsFullySeparableLocal (reduced {a} ψ) := by
  apply ensemble_sep
  refine ⟨K, inferInstance, c, fun k => putBack a b (v k) (u k), ?_, hc, ?_⟩
  · intro k t
    change overlap (putBack a b (v k) (u k) t) (putBack a b (v k) (u k) t) = 1
    unfold putBack
    split
    · exact hv k
    · exact hu _ _
  have sur : Surjective (restrictAt ({a} : Finset V)) := by
    intro r
    refine ⟨joinLocal {a} (fun _ => 0) r, ?_⟩
    ext i
    simp [restrictAt, joinLocal, i.property]
  intro x y
  obtain ⟨x, rfl⟩ := sur x
  obtain ⟨y, rfl⟩ := sur y
  rw [one_eq, he]
  simp only [mix, putBack_atom a b hab]

end
end Loss
