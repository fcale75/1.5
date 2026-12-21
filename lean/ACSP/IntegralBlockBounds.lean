import ACSP.DescentShimura
import ACSP.IntegralSpecialLevel

/-! # Compact bounds for the diagonal image of the integral special unitary group

An integral basis over ℤ gives a compact bound on the regular representation
without assuming that the chosen quadratic generator gives an integral basis.
-/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix Shear NumberField Topology Arithmetic.LocalIsometry
open scoped NumberField.AdeleRing Matrix
noncomputable section
attribute [local instance] hausdorff disconnected_space

theorem additive_bound {L R : Type} [Field L] [NumberField L] [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] (f : L →+ R)
    (O : Subring R) (cp : IsCompact (O : Set R)) :
    ∃ S : Set R, IsCompact S ∧ ∀ z : L, IsIntegral ℤ z → f z ∈ S := by
  let b := RingOfIntegers.basis L
  let J := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  let g := f.comp (algebraMap (𝓞 L) L).toAddMonoidHom
  let T := fun x : J → R => ∑ j, x j * g (b j)
  have c : Continuous T :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  refine ⟨_,(isCompact_univ_pi (fun _ : J => cp)).image c,?_⟩
  intro z hz
  let u : 𝓞 L := ⟨z,hz⟩
  refine ⟨fun j => (b.repr u j : R),fun i _ => intCast_mem O _,?_⟩
  change ∑ j, (b.repr u j : R) * g (b j) = g u
  conv_rhs => rw [← b.sum_repr u,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]

theorem unit_bound {R : Type} [Monoid R] [TopologicalSpace R] [T1Space R] [ContinuousMul R]
    (S : Set R) (cp : IsCompact S) :
    ∃ V : Set Rˣ, IsCompact V ∧ ∀ x : Rˣ, x.val ∈ S → (x⁻¹).val ∈ S → x ∈ V := by
  exact ⟨_,Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (cp.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr cp)),fun _ h h' => ⟨h,h'⟩⟩

variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))

theorem block_bound :
    ∃ V : Set (GL (Fin 3) (Block F)), IsCompact V ∧
      ∀ x ∈ integralSpecial H, blocks t a x.val.2 ∈ V := by
  have cp : IsCompact ((integers F).matrix (n := Fin 2) : Set (Block F)) :=
    vectors_compact _ (vectors_compact _ (FiniteIdeles.compact_integral F))
  obtain ⟨S,c,b⟩ := additive_bound (blockMap a).toAddMonoidHom _ cp
  let T := fun M : Mat (Block F) => outside F t • M + (1 - outside F t) • (1 : Mat (Block F))
  have ct : Continuous T := by
    apply continuous_matrix
    intro i j
    apply continuous_matrix
    intro k l
    change Continuous (fun M : Mat (Block F) => outside F t * M i j k l +
      (1 - outside F t) * (1 : Mat (Block F)) i j k l)
    exact (continuous_const.mul (((continuous_id (X := Mat (Block F))).matrix_elem i j).matrix_elem k l)).add continuous_const
  have m : IsCompact {M : Mat (Block F) | ∀ i j, M i j ∈ S} :=
    vectors_compact _ (vectors_compact _ c)
  obtain ⟨V,v,bound⟩ := unit_bound _ (m.image ct)
  have mem (x : GU H) (hx : x ∈ integralSpecial H) :
      (blocks t a x.val.2).val ∈ T '' {M : Mat (Block F) | ∀ i j, M i j ∈ S} := by
    refine ⟨(blockMap a).mapMatrix x.val.2.val,fun i j => b _ (hx.2.1 i j),?_⟩
    exact Matrix.ext fun i j => Matrix.ext fun k l => (entry (t := t) x.val.2 i j k l).symm
  refine ⟨V,v,fun x hx => bound _ (mem x hx) ?_⟩
  rw [← map_inv]
  exact mem x⁻¹ ((integralSpecial H).inv_mem hx)

end
end ACSP.Picard.Sim.Away.Quadratic
