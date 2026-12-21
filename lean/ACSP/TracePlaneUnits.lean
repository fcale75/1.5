import ACSP.UnramifiedBinary
import ACSP.TracePlane
import ACSP.LocalNormParity

/-! # The quadratic plane represents all integral units -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

variable {D : Type} [DivisionRing D] [Algebra (v.adicCompletion F) D] [StarRing D]
    (B : QuaternionModel (v.adicCompletion F) D)
local notation "ι" => algebraMap (v.adicCompletion F) D

theorem of_norm_le {r : K} (le : ‖r‖ ≤ 1) : r ∈ O :=
  Valued.toNormedField.norm_le_one_iff.mp le

theorem unit_of_bound {x : O} (h : 1 ≤ ‖x.val‖) : IsUnit x := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one,
    ← Valued.toNormedField.norm_eq_one_iff]
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr x.property) h

set_option maxHeartbeats 420000 in
/-- The choice of u ensures that the reduction of the characteristic
polynomial has no scalar root. This holds also in residue characteristic two. -/
theorem unit_polynomial {u : D} (one : ‖B.nrd u‖ = 1)
    (far : ∀ c : K, 1 ≤ ‖B.nrd (u - ι c)‖) :
    ∃ T N : O, ι T.val = u + star u ∧ N.val = B.nrd u ∧
      ∀ x : O, IsUnit (x^2 - T*x + N) := by
  obtain ⟨T,tr⟩ := B.fixed (show star (u + star u) = u + star u by simp [add_comm])
  have lt : ‖T‖ ≤ 1 := by
    have h := B.trace_le u tr
    rw [one] at h
    nlinarith
  let T₀ : O := ⟨T,of_norm_le v lt⟩
  let N₀ : O := ⟨B.nrd u,of_norm_le v one.le⟩
  have good (x : O) : IsUnit (x^2 - T₀*x + N₀) := by
    refine unit_of_bound v (x := x^2 - T₀*x + N₀) ?_
    let f := (O).subtype
    have hh (z : O) : z.val = f z := rfl
    rw [hh]
    rw [map_add,map_sub,map_pow,map_mul]
    rw [show f x = x.val from rfl, show f T₀ = T from rfl, show f N₀ = B.nrd u from rfl]
    have e := far x.val
    rw [B.nrd_shift _ tr,show B.nrd u - x.val*(T-x.val) =
      x.val^2 - T*x.val + B.nrd u by ring] at e
    exact e
  exact ⟨T₀,N₀,tr,rfl,good⟩

theorem plane_units {u : D} (one : ‖B.nrd u‖ = 1)
    (far : ∀ c : K, 1 ≤ ‖B.nrd (u - ι c)‖) {t : K} (unit : ‖t‖ = 1) :
    ∃ x y : K, B.nrd (y • u - ι x) = t := by
  obtain ⟨T,N,tr,eqN,good⟩ := unit_polynomial v B one far
  let t₀ : O := ⟨t,of_norm_le v unit.le⟩
  have := LocalHamilton.henselian v
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨x,y,eq⟩ := unit_binary good (unit_of_bound v (x := t₀) unit.ge)
  have h := congrArg (O).subtype eq
  simp only [map_add,map_sub,map_pow,map_mul] at h
  change x.val^2 - T.val*x.val*y.val + N.val*y.val^2 = t at h
  rw [eqN] at h
  exact ⟨x.val,y.val,(plane_norm B tr _ _).trans h⟩

end
end ACSP.LocalQuaternion

