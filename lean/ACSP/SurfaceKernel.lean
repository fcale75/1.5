import ACSP.SurfaceLevel
import ACSP.SplitLevel

/-!
# The kernel of projection away from t

Inside the split special linear group the intersection with the
matrix level at depth 2q+2 is exactly the kernel of the first
coefficient map at depth 2q+1. The bases at the split places can
be changed independently before taking the intersection.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Sp Shear
open scoped Matrix
noncomputable section

variable {t q : ℕ} [Fact t.Prime] {I A B : Type} [Group A] [Group B]
local notation "O" => PadicInt.subring t

theorem next_from_entries (x : Split ℚ_[t] I)
    (h : ∀ i, ∃ X : Mat O, (x i).val = entry ((t:O)^(2*q+2)) X) :
    ∃ y : J t I q, y ∈ (red t I q).ker ∧
      ∀ i, SpecialLinearGroup.map (O).subtype (y i).val = x i := by
  choose X hx using h
  let Z (i : I) := 1 + (t:O)^(2*q+1) • ((t:O) • X i)
  have eq (i : I) : (O).subtype.mapMatrix (Z i) = (x i).val := by
    rw [hx,entry,pow_succ _ (2*q+1),mul_smul]
  have det (i : I) : (Z i).det = 1 := by
    apply (O).subtype_injective
    rw [RingHom.map_det,eq,(x i).property,map_one]
  let y : J t I q := fun i => ⟨⟨Z i,det i⟩,(t:O) • X i,rfl⟩
  refine ⟨y,?_,fun i => Subtype.ext (eq i)⟩
  apply ((M t I q).next_iff (padic_nz t) y).mpr
  intro i a b
  have same : (M t I q).integralY y i = (t:O) • X i := by
    apply Matrix.ext
    intro j k
    apply (O).subtype_injective
    exact congrArg (fun A : Mat ℚ_[t] => A j k)
      (standard_direction (padic_nz t) y i ((t:O) • X i) rfl)
  let r : O →+* ZMod t := PadicInt.toZMod
  change r ((M t I q).integralY y i a b) = 0
  rw [same,Matrix.smul_apply,smul_eq_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

def matrixLevel (q : ℕ) (Y : I → Mat ℚ_[t]) (x : Split ℚ_[t] I) : Prop :=
  ∀ i, ∃ X : Mat O, (changeSL (asUnit (Y i))⁻¹ (x i)).val = entry ((t:O)^(2*q+2)) X

theorem undo_change (g : GL (Fin 3) ℚ_[t]) (a : SpecialLinearGroup (Fin 3) ℚ_[t]) :
    changeSL g⁻¹ (changeSL g a) = a := by
  apply Subtype.ext
  change (g⁻¹).val * (g.val * a.val * (g⁻¹).val) * (g⁻¹⁻¹).val = _
  rw [inv_inv,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]

variable (Y : I → Mat ℚ_[t]) (j : Split ℚ_[t] I →* A)

theorem away_iff (a : A) :
    a ∈ awayLevel (j.comp (splitMap (O) t (2*q) Y)) ↔
      ∃ x, matrixLevel q Y x ∧ j x = a := by
  constructor
  · rintro ⟨h,mem,rfl⟩
    refine ⟨splitMap (O) t (2*q) Y h,?_,rfl⟩
    intro i
    obtain ⟨X,e⟩ := (next_reduction mem).2 i
    refine ⟨X,?_⟩
    change (changeSL (asUnit (Y i))⁻¹ (changeSL (asUnit (Y i))
      (SpecialLinearGroup.map (O).subtype (h i).val))).val = _
    rw [undo_change]
    exact e
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,mem,e⟩ := next_from_entries
    (fun i => changeSL (asUnit (Y i))⁻¹ (x i)) hx
  refine ⟨y,mem,congrArg j (funext fun i => ?_)⟩
  change changeSL (asUnit (Y i)) (SpecialLinearGroup.map (O).subtype (y i).val) = x i
  rw [e]
  simpa only [inv_inv] using undo_change (asUnit (Y i))⁻¹ (x i)

section
variable [Finite I]

theorem entry_open (b : O) (hb : b.val ≠ 0) :
    IsOpen {A : Mat ℚ_[t] | ∃ X : Mat O, A = entry b X} := by
  have op : IsOpen (O : Set ℚ_[t]) := by
    change IsOpen {x : ℚ_[t] | ‖x‖ ≤ 1}
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : ℚ_[t]) one_ne_zero
  let f := fun A : Mat ℚ_[t] => b.val⁻¹ • (A - 1)
  have eq : {A : Mat ℚ_[t] | ∃ X : Mat O, A = entry b X} =
      ⋂ i, ⋂ j, {A | f A i j ∈ O} := by
    ext A
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · rintro ⟨X,rfl⟩ i j
      unfold f
      rw [entry_val,add_sub_cancel_left,inv_smul_smul₀ hb]
      exact (X i j).property
    intro h
    let X : Mat O := of fun i j => ⟨_,h i j⟩
    refine ⟨X,?_⟩
    rw [entry_val,show (O).subtype.mapMatrix X = f A from rfl]
    unfold f
    rw [smul_inv_smul₀ hb,add_sub_cancel]
  rw [eq]
  have ct : Continuous f := continuous_const_smul _ |>.comp (continuous_id.sub continuous_const)
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    op.preimage (ct.matrix_elem i j)

def localLevel (q : ℕ) (Y : I → Mat ℚ_[t]) : OpenSubgroup (Split ℚ_[t] I) where
  toSubgroup := awayLevel (splitMap (O) t (2*q) Y)
  isOpen' := by
    have eq : (awayLevel (splitMap (O) t (2*q) Y) : Set (Split ℚ_[t] I)) =
        ⋂ i, {x | ∃ X : Mat O, (changeSL (asUnit (Y i))⁻¹ (x i)).val =
          entry ((t:O)^(2*q+2)) X} := by
      ext x
      simp only [SetLike.mem_coe,Set.mem_iInter,Set.mem_ofPred_eq]
      exact (away_iff (q := q) Y (MonoidHom.id _) x).trans
        (show (∃ y, matrixLevel q Y y ∧ y = x) ↔ _ by simp [matrixLevel])
    change IsOpen (awayLevel (splitMap (O) t (2*q) Y) : Set (Split ℚ_[t] I))
    rw [eq]
    apply isOpen_iInter_of_finite
    intro i
    have nz : ((t:O)^(2*q+2)).val ≠ 0 := by
      rw [Subring.coe_pow,Subring.coe_natCast]
      exact pow_ne_zero _ (padic_nz t)
    have ct : Continuous fun x : Split ℚ_[t] I => (x i).val :=
      continuous_subtype_val.comp (continuous_apply i)
    exact (entry_open _ nz).preimage
      ((continuous_const.mul ct).mul continuous_const :
       Continuous fun x : Split ℚ_[t] I => (changeSL (asUnit (Y i))⁻¹ (x i)).val)

theorem localLevel_compact {k : Type} [Field k] [IsAlgClosed k] (tk : (t:k) ≠ 0) :
    IsCompact (localLevel q Y : Set (Split ℚ_[t] I)) := by
  let _ : CompactSpace O := PadicInt.compactSpace t
  have : CompactSpace (J t I q) := standard_compact
  obtain ⟨ψ,ψ₀,H⟩ := padic_conductor tk
  change IsCompact (((M t I q).nextLevel (padic_nz t) PadicInt.toZMod).map
    (splitMap (O) t (2*q) Y) : Set (Split ℚ_[t] I))
  rw [Subgroup.coe_map]
  exact (isCompact_iff_compactSpace.mpr ((M t I q).next_compact (padic_nz t) H)).image
    (split_cont _ _ _ _)

end

end
end ACSP.Picard.Sim
