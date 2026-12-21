import ACSP.CurveSquarePair

/-! # Identifying a theta commutator from its action on zeros -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {p : ℕ} [Fact p.Prime]

theorem same_move {m : ℕ} {x : Points k} {f g : Space k m ≃ₗ[k] Space k m}
    (a : Moves x f) (b : Moves x g) : ∃ c : kˣ, ∀ z, f z = c.val • g z := by
  obtain ⟨c,h⟩ := rigid (g.symm.trans f) (by
    intro z P
    change vanishes (f (g.symm z)) P ↔ _
    rw [a,← b,g.apply_symm_apply])
  exact ⟨c,fun z => by simpa using h (g z)⟩

theorem lift_scalar (odd : Odd p) {n : ℕ} {x y : Points k}
    (hx : p^n • x = 0) (hy : p^n • y = 0)
    {f g : Space k (p^n) ≃ₗ[k] Space k (p^n)} (a : Moves x f) (b : Moves y g)
    {c : kˣ} (h : ∀ z, f (g z) = c.val • g (f z)) :
    ((polynomialSections k p odd).level n).pair x y = Additive.ofMul c := by
  have pos := pow_pos odd.pos n
  let L := (lifts k pos).level pos
  obtain ⟨u,hu⟩ := same_move ((lifts k pos).moves pos hx) a
  obtain ⟨v,hv⟩ := same_move ((lifts k pos).moves pos hy) b
  apply L.unique hx hy
  intro z
  change _ = c.val • _
  unfold L
  rw [hu,hv,hv,hu,map_smul,map_smul,h,smul_comm c.val,smul_comm u.val,
    smul_comm c.val]

end
end ACSP.Inversion.HamiltonCurve.Pole
