import ACSP.SurfaceVanishing

/-! # The rational trace form of a unitary surface -/
namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [StarRing K] [NumberField K]
local notation "V" => Fin 3 → K
variable (w : K) (H : Mat K)

/-- The first argument of the Hermitian form is linear. -/
def pairing : LinearMap.BilinForm ℚ (V) where
  toFun x := {
    toFun y := Algebra.trace ℚ K (w * (x ⬝ᵥ H *ᵥ star y))
    map_add' y z := by rw [star_add,mulVec_add,dotProduct_add,mul_add,map_add]
    map_smul' r y := by
      rw [star_smul,star_trivial,mulVec_smul,dotProduct_smul,mul_smul_comm,map_smul]
      rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,add_dotProduct, mul_add,map_add]
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,RingHom.id_apply,LinearMap.smul_apply,
      smul_dotProduct,mul_smul_comm,map_smul]

theorem pairing_apply (x y : V) :
    pairing w H x y = Algebra.trace ℚ K (w * (x ⬝ᵥ H *ᵥ star y)) := rfl

theorem balanced (b : K) (x y : V) :
    pairing w H (b • x) y = pairing w H x (star b • y) := by
  rw [pairing_apply,pairing_apply,star_smul,star_star,mulVec_smul,dotProduct_smul,smul_dotProduct]

theorem skew (hw : star w = -w) (herm : Hᴴ = H) (x y : V) :
    pairing w H y x = -pairing w H x y := by
  have e : star (y ⬝ᵥ H *ᵥ star x) = x ⬝ᵥ H *ᵥ star y := by
    conv_lhs => arg 1; lhs; rw [← star_star y]
    rw [← star_dotProduct (H *ᵥ star x) (star y),star_mulVec,star_star,herm,dotProduct_mulVec]
  rw [pairing_apply,pairing_apply,← Algebra.trace_eq_of_algEquiv starRingAut.toRatAlgEquiv
    (w * (y ⬝ᵥ H *ᵥ star x))]
  change Algebra.trace ℚ K (star (w * (y ⬝ᵥ H *ᵥ star x))) = _
  rw [star_mul,e,hw,mul_neg,mul_comm,map_neg]

theorem alternating (hw : star w = -w) (herm : Hᴴ = H) :
    (pairing w H).IsAlt := by
  intro x
  have e := skew w H hw herm x x
  linarith

theorem separate (nz : w ≠ 0) {x : V} (zero : ∀ y, pairing w H x y = 0) :
    x ᵥ* H = 0 := by
  funext j
  apply mul_left_cancel₀ nz
  rw [Pi.zero_apply,mul_zero]
  apply (traceForm_nondegenerate ℚ K).1
  intro b
  have h := zero (star (Pi.single j b))
  rw [pairing_apply,star_star,dotProduct_mulVec,dotProduct_single,← mul_assoc] at h
  exact h

theorem nondegenerate (nz : w ≠ 0) (hw : star w = -w) (herm : Hᴴ = H) (unit : IsUnit H) :
    (pairing w H).Nondegenerate := by
  have left (x : V) (h : ∀ y, pairing w H x y = 0) : x = 0 :=
    vecMul_injective_of_isUnit unit ((separate w H nz h).trans (zero_vecMul H).symm)
  exact ⟨left,fun y hy => left y (fun x => by rw [skew w H hw herm,hy,neg_zero])⟩

end
end ACSP.Picard.Sim.PEL
