import ACSP.SymmetryCentralizer

/-! # A generator of the diagonal torus modulo scalars and units -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Sp.Line
noncomputable section
variable {P : Type} [Field P] {O : Subring P}
local notation "G" => GL (Fin 2) P
local notation "J" => scaling P (-1)
local notation "W" => interchange P
local notation "Δ" => GeneralLinearGroup.det
local notation "Z" => GeneralLinearGroup.scalar (Fin 2) (R := P)
local notation "D" => scaling P

variable [CharZero P]

theorem primitive_ratio (e : G ≃* G) (sign : e J = J)
    (int : ∀ g, integralGL O g → integralGL O (e g))
    (π : Pˣ) (gen : ∀ u : Pˣ, ∃ n : ℤ, ∃ v : Pˣ,
      v.val ∈ O ∧ v.inv ∈ O ∧ u = π^n*v)
    {a b : Pˣ} (image : e (D π) = Z b * D a) :
    ∃ m : ℤ, (π / a^m).val ∈ O ∧ (π / a^m).inv ∈ O := by
  have comm : Commute (e.symm (D π)) J := by
    have c := (scaling_commute π (-1)).map e.symm
    rwa [e.symm_apply_eq.mpr sign.symm] at c
  obtain ⟨u,w,h⟩ := sign_centralizer comm
  obtain ⟨m,v,hv,hi,eq⟩ := gen u
  obtain ⟨c,hc⟩ := central_scalar_of_commute (g := e (Z w)) (fun g => by
    obtain ⟨k,rfl⟩ := e.surjective g
    exact (central_scalar w k).map e)
  have eqn := congrArg e h
  rw [e.apply_symm_apply,eq,map_mul (scaling P),map_zpow,map_mul e,hc,map_mul e,
    map_zpow,image,(central_scalar b (D a)).mul_zpow,← map_zpow (Z),
    ← map_zpow (scaling P)] at eqn
  rw [← mul_assoc,← mul_assoc,← map_mul (Z)] at eqn
  have rearr : e (D v) = Z (c*b^m)⁻¹ * D (π/a^m) := by
    have j := inv_mul_eq_iff_eq_mul.mpr eqn
    rw [_root_.mul_inv_rev,← map_inv (Z), (central_scalar _ (D (a^m))⁻¹).eq.symm,
      mul_assoc,← map_inv (scaling P),← map_mul,inv_mul_eq_div] at j
    exact j.symm
  have mem := int (D v) (scaling_integral hv hi)
  rw [rearr] at mem
  exact ⟨m,(integral_diagonal mem).2.2⟩

end
end ACSP.ClassSet.Neighbor
