import ACSP.HurwitzPerpCount

/-! # The first pair of a symplectic frame and the frame orthogonal to it -/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)
variable {n : ℕ} (alt : B.IsAlt)

def Good (x : Fin n → V × V) : Prop :=
  ∀ i j, B (x i).1 (x j).1 = 0 ∧ B (x i).2 (x j).2 = 0 ∧
    B (x i).1 (x j).2 = (if i = j then 1 else 0) ∧
    B (x i).2 (x j).1 = -(if i = j then 1 else 0)

abbrev Frame (n : ℕ) := {x : Fin n → V × V // Good B x}

def headPair (x : Frame B (n+1)) : Pair B :=
  ⟨x.val 0,by simpa using (x.property 0 0).2.2.1⟩

theorem tail_mem (x : Frame B (n+1)) (i : Fin n) :
    (x.val i.succ).1 ∈ perp B (headPair B x) ∧
      (x.val i.succ).2 ∈ perp B (headPair B x) := by
  have h := x.property 0 i.succ
  rw [perp_iff,perp_iff]
  simp only [headPair]
  simp only [ite_eq_right (Ne.symm (Fin.succ_ne_zero i)),neg_zero] at h
  exact ⟨⟨h.1,h.2.2.2⟩,h.2.2.1,h.2.1⟩

def tailFrame (x : Frame B (n+1)) :
    Frame (B.restrict (perp B (headPair B x))) n :=
  ⟨fun i => (⟨_,(tail_mem B x i).1⟩,⟨_,(tail_mem B x i).2⟩),by
    intro i j
    have h := x.property i.succ j.succ
    simp only [Fin.succ_inj] at h
    exact h⟩

end
end ACSP.Hurwitz.SymplecticCount
