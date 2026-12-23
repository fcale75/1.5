import ACSP.DihedralIntegerDensity

/-! # The closure of a rational lattice in the coordinates of an integral basis -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates

variable {L : Submodule ℤ D} [Submodule.IsLattice ℚ L] (b : Basis (Fin 4) ℤ L)
local notation "e" => Basis.equivFun (Basis.extendOfIsLattice ℚ b)

omit [StarRing D] in
theorem member (x : D) :
    x ∈ L ↔ ∀ i, ∃ n : ℤ, (n : ℚ) = (e) x i := by
  have span : Submodule.span ℤ (Set.range (b.extendOfIsLattice ℚ)) = L := by
    have eq : ⇑(b.extendOfIsLattice ℚ) = L.subtype ∘ b :=
      funext (Basis.extendOfIsLattice_apply ℚ b)
    rw [eq,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
  conv_lhs => rw [← span]
  rw [Basis.mem_span_iff_repr_mem]
  exact forall_congr' fun i => exists_congr fun n => by
    rw [algebraMap_int_eq]
    rfl

theorem coordinates_range :
    coordinates B v (e) '' (localMap B v '' (L : Set D)) =
      Set.range (fun y : Fin 4 → ℤ => fun i => (y i : Kᵥ)) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    choose y hy using (member b x).mp hx
    refine ⟨y,?_⟩
    rw [rational]
    funext i
    change (y i : Kᵥ) = scalarMap v ((e) x i)
    rw [← hy,map_intCast]
  rintro ⟨y,rfl⟩
  let x := (e).symm (fun i => (y i : ℚ))
  have eq (i) : (e) x i = (y i : ℚ) := congrFun ((e).apply_symm_apply _) i
  refine ⟨_,⟨x,(member b x).mpr (fun i => ⟨y i,(eq i).symm⟩),rfl⟩,?_⟩
  rw [rational]
  funext i
  change scalarMap v ((e) x i) = (y i : Kᵥ)
  rw [eq,map_intCast]

theorem order_closure :
    closure (localMap B v '' (L : Set D)) =
      coordinates B v (e) ⁻¹' (LocalIsometry.vectors (Fin 4) (Oᵥ : Set Kᵥ)) := by
  rw [(coordinates B v (e)).isEmbedding.closure_eq_preimage_closure_image,coordinates_range]
  apply congrArg (Set.preimage _)
  apply Set.Subset.antisymm
  · apply closure_minimal _ (LocalIsometry.vectors_compact _
      (isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v))).isClosed
    rintro _ ⟨y,rfl⟩ i
    exact intCast_mem _ _
  exact fun x hx => tuple_approximation v x hx

end Coordinates
end
end ACSP.Hermitian.Orders
