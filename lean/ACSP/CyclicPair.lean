import ACSP.CyclicLattice
import ACSP.TateAdjoint

/-! # The discriminant group for an index p sublattice

On the chosen pair the original and changed lattices are (1,1)
and (1,p). The map from the discriminant group to the p-torsion of
the original lattice sends (x,y) to (x,0), with kernel the y-axis.
-/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open RankOne Tate Sp
open scoped Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def axes {R : Type} [CommRing R] (a b : R) : Vec Unit R →ₗ[R] Vec Unit R where
  toFun x j := Sum.elim (fun _ => a) (fun _ => b) j * x j
  map_add' x y := by ext j; exact mul_add _ _ _
  map_smul' a x := by ext j; exact mul_left_comm _ _ _

def first (p : ℕ) [Fact p.Prime] := axes (1 : ZMod p) 0
def second (p : ℕ) [Fact p.Prime] := axes (0 : ZMod p) 1
def changePair (p : ℕ) [Fact p.Prime] : Isogeny (first p) where
  B := axes 1 p
  C := axes p 1
  right x := by ext (j|j) <;> simp [axes]
  left x := by ext (j|j) <;> simp [axes]
  reduce x := by ext (j|j) <;> simp [axes,red,first]

theorem dual_pair (p : ℕ) [Fact p.Prime] : Dual (changePair p) (second p) where
  reduce x := by ext (j|j) <;> simp [axes,red,second,changePair]
  adj x y := by
    simp [form,Matrix.J,dotProduct,Fintype.sum_sum_type,
      first,second,axes,Matrix.mulVec,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]

theorem first_mem (p : ℕ) [Fact p.Prime] :
    Sp.basis (ZMod p) (Sum.inl ()) ∈ (first p).range := by
  refine ⟨Sp.basis (ZMod p) (Sum.inl ()),?_⟩
  ext (j|j) <;> simp [first,axes,Sp.basis]

theorem mem_image (z : Vec Unit ℤ_[p]) :
    z ∈ (changePair p).B.range ↔ (p : ℤ_[p]) ∣ z (.inr ()) := by
  refine ⟨(changePair p).second ⟨first_mem p,(dual_pair p).isotropic⟩,?_⟩
  rintro ⟨w,hw⟩
  refine ⟨Sum.elim (fun _ => z (.inl ())) (fun _ => w),?_⟩
  ext (j|j) <;> simp [changePair,axes,hw]

def stdDiag (p : ℕ) [Fact p.Prime] := Tate.diag (1 : ℤ_[p]) (by simp)
def newDiag (p : ℕ) [Fact p.Prime] := Tate.diag (p : ℤ_[p])
  (by rw [PadicInt.coe_natCast]; exact Picard.padic_nz _)

variable {A X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace X]
    (B : Block p A X)

theorem Block.level_on_pair (r : ℤ_[p]) (hr : (r : ℚ_[p]) ≠ 0)
    {L : Submodule ℤ_[p] (Vec Unit ℤ_[p])} (mem : ∀ z, z ∈ L ↔ r ∣ z (.inr ())) :
    Level B.ι () L (B.level (Tate.diag r hr)) := by
  have maps (g : Group₂ ℚ_[p]) (h : Preserves () L g) (v) (hv : v ∈ vectors (Tate.diag r hr)) :
      g.val *ᵥ v ∈ vectors (Tate.diag r hr) := by
    obtain ⟨s,t,ht,rfl⟩ := (diag_vectors r hr _).mp hv
    let x : Vec Unit ℤ_[p] := Sum.elim (fun _ => s) (fun _ => t)
    obtain ⟨u,w,hw,e⟩ := h x ((mem x).mpr ht)
    have div : r ∣ w := by simpa [insertPair] using (mem _).mp hw
    exact (diag_vectors _ _ _).mpr ⟨u,w,div,e⟩
  intro g h k
  apply B.admits
  intro v
  refine ⟨fun hv => ?_,maps g h v⟩
  have e := maps g⁻¹ k _ hv
  rwa [Matrix.mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec] at e

theorem Block.standard : Level B.ι () ⊤ (B.level (stdDiag p)) :=
  B.level_on_pair _ _ (fun _ => iff_of_true Submodule.mem_top (one_dvd _))

theorem Block.changed : Level B.ι () (changePair p).B.range (B.level (newDiag p)) :=
  B.level_on_pair _ _ mem_image

end
end ACSP.Arithmetic.Dihedral.Cyclic
