import ACSP.RegularJacquet

/-!
# Conjugating the original character at an integral representative

No compatibility between the chosen lifts of residue matrices and
multiplication is needed. Conjugate first over O, then reduce.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {G : Type} {B F I J k V : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [Fintype J] [DecidableEq J]
    {P : Subgroup G} {O : Subring F} {t q : ℕ} [Fact t.Prime]
    {π : O} {r : O →+* ZMod t} {ψ₀ : ZMod t → kˣ}
    {ρ : G →* V ≃ₗ[k] V} {v : V} {d : I → J → ZMod t}

def liftMatrix (O : Subring F) (X : Matrix J J (ZMod t)) : Matrix J J O :=
  X.map (fun z => (z.val : O))

theorem reduce_lift (r : O →+* ZMod t) (X : Matrix J J (ZMod t)) :
    r.mapMatrix (liftMatrix O X) = X := by
  ext i j
  change r ((X i j).val : O) = X i j
  rw [map_natCast,ZMod.natCast_zmod_val]

namespace Blocks

theorem conjugate_block {b : O} (D : Blocks P b I J B) (h : G)
    (i : I) (C : GL J O) (mh : D.matrix i h = O.subtype.mapMatrix C.val)
    (X : Matrix J J O) :
    h⁻¹ * (D.block i X).val * h = (D.block i (C.inv * X * C.val)).val := by
  apply D.separate
  · rw [map_mul,map_mul,D.scalar_block,D.scalar_block,mul_one,map_inv,inv_mul_cancel]
  intro j
  rw [map_mul,map_mul]
  by_cases e : j = i
  · subst j
    have inv : D.matrix i h⁻¹ = O.subtype.mapMatrix C.inv := by
      have e : O.subtype.mapMatrix C.val * O.subtype.mapMatrix C.inv = 1 := by
        rw [← map_mul,C.val_inv,map_one]
      rw [← Matrix.mul_one (D.matrix i h⁻¹),← e,← Matrix.mul_assoc,← mh,
        ← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
    rw [D.at_block,D.at_block,inv,mh,entry,entry,← map_mul,← map_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.add_mul,C.inv_val,Matrix.mul_smul,Matrix.smul_mul]
  rw [D.off_block _ _ e,D.off_block _ _ e,Matrix.mul_one,← map_mul,inv_mul_cancel,map_one]

variable (D : Blocks P (π^(q+1)) I J B)

noncomputable def residue (i : I) (X : Matrix J J (ZMod t)) : G :=
  (D.block i (π^q • liftMatrix O X)).val

theorem residue_action (top : D.Highest ψ₀ r ρ v d) (i : I) (h : G)
    (int : ∃ C : GL J O, D.matrix i h = O.subtype.mapMatrix C.val) :
    ∃ C : GL J (ZMod t), ∀ X, ρ (h⁻¹ * D.residue i X * h) v =
      (ψ₀ (trace (diagonal (d i) * (C.inv * X * C.val))) : k) • v := by
  obtain ⟨C,mh⟩ := int
  refine ⟨GeneralLinearGroup.map r C,fun X => ?_⟩
  unfold residue
  rw [D.conjugate_block h i C mh,Matrix.mul_smul,Matrix.smul_mul,top i _,
    map_mul,map_mul,reduce_lift]
  rfl

end Blocks

variable {T : Type*} [CommGroup T] [TopologicalSpace G] [TopologicalSpace T]
    {U : Subgroup G} {τ : T →* G} {K : Set G} {w : V}

/-- An injection has a compact witness for every nonzero vector,
including the original vector before passing to smaller depth. -/
theorem Induced.at_vector (A : Induced ρ U τ K w) (iw : Iwasawa U τ K)
    (nv : v ≠ 0) : Nonempty (Induced ρ U τ K v) := by
  refine ⟨⟨A.χ,A.lc,A.f,A.inj,A.smooth,A.equiv,A.unip,A.torus,?_⟩⟩
  by_contra! zero
  apply nv
  apply A.inj
  rw [map_zero]
  funext g
  obtain ⟨u,hu,t,h,hh,rfl⟩ := iw g
  rw [mul_assoc,A.unip _ hu,A.torus,zero h hh,mul_zero]
  rfl

end ACSP.Picard
