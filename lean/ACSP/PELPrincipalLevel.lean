import ACSP.PELBlockAction
import ACSP.PrincipalDualBlocks

/-! # The principal subgroup in the surface tower acts trivially modulo the same power
on the self-dual lattice, and conversely. -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {t : ℕ} [Fact t.Prime]
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℚ_[t]
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3) → ℚ_[t]
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] ℚ_[t]) → (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]))
local notation "k" => ℚ_[t]
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "N" => Fintype.card (T) = Module.finrank ℚ E


local notation "O" => PadicInt.subring t
local notation "L" => fun n => Submodule.span ℤ_[t] (Set.range (goodBasis d s n))

theorem lattice_mem (count : N) (x : M) :
    x ∈ (L) count ↔ ∀ z, latticeCoordinates d s count x z ∈ O := by
  rw [goodBasis_span,lattice_span]
  rfl

theorem lattice_multiple (count : N) (b : O) (x : M) :
    (∃ u ∈ (L) count, x = b.val • u) ↔
    ∀ z, ∃ c : O, latticeCoordinates d s count x z = b.val * c.val := by
  constructor
  · rintro ⟨u,hu,rfl⟩ z
    refine ⟨⟨_,(lattice_mem d s count u).mp hu z⟩,?_⟩
    rw [map_smul]
    rfl
  intro h
  choose c hc using h
  let u := (latticeCoordinates d s count).symm (fun z => (c z).val)
  have e := (latticeCoordinates d s count).apply_symm_apply (fun z => (c z).val)
  refine ⟨u,?_,?_⟩
  · rw [lattice_mem]
    unfold u
    rw [e]
    exact fun z => (c z).property
  apply (latticeCoordinates d s count).injective
  unfold u
  rw [map_smul,e]
  exact funext hc

def columnCongruence (count : N) (b : O) (g : groupOver k a d) (τ : T) : Prop :=
  ∀ x ∈ (L) count, ∀ j, ∃ c : O,
    latticeCoordinates d s count ((pelAction k a d g).2 x - x) (τ,j) = b.val * c.val

theorem columnCongruence_iff (count : N) (b : O) (g : groupOver k a d)
    (τ : T) (A : Matrix (Fin 3) (Fin 3) k)
    (act : ∀ x : M, (fun j => latticeCoordinates d s count ((pelAction k a d g).2 x) (τ,j)) =
      A *ᵥ (fun j => latticeCoordinates d s count x (τ,j))) :
    columnCongruence d s count b g τ ↔ fixesColumns b A := by
  constructor
  · intro h v hv j
    let x := (latticeCoordinates d s count).symm (fun z => v z.2)
    have e : latticeCoordinates d s count x = fun z => v z.2 :=
      (latticeCoordinates d s count).apply_symm_apply _
    have hx : x ∈ (L) count := by
      rw [lattice_mem,e]
      exact fun z => hv z.2
    obtain ⟨c,hc⟩ := h x hx j
    rw [map_sub,Pi.sub_apply,congrFun (act x) j,e] at hc
    exact ⟨c,hc⟩
  intro h x hx j
  rw [map_sub,Pi.sub_apply,congrFun (act x) j]
  exact h (fun l => latticeCoordinates d s count x (τ,l))
    (fun l => (lattice_mem d s count x).mp hx (τ,l)) j

theorem pel_level_iff (count : N) (hs : Section s) (g : groupOver k a d) (q : ℕ) :
    splitOver k d count s hs g ∈ fullLevel t (I) q ↔
      ∀ x ∈ (L) count, ∃ u ∈ (L) count,
        (pelAction k a d g).2 x - x = (t:k)^(2*q+2) • u := by
  have ne : Nonempty (T) := Fintype.card_pos_iff.mp (by rw [count]; exact Module.finrank_pos)
  let _ : Nonempty (I) := ne.map below
  let b := (t:O)^(2*q+2)
  have val : (t:k)^(2*q+2) = b.val := by
    change _ = (O).subtype ((t:O)^(2*q+2))
    rw [map_pow,map_natCast]
  rw [full_iff_columns,val]
  simp only [lattice_multiple]
  have e (i : I) := columnCongruence_iff d s count b g (s i) _ (chosen_action d s count hs i g)
  have f (i : I) := columnCongruence_iff d s count b g (bar (s i)) _ (conjugate_action d s count hs i g)
  constructor
  · rintro h x hx ⟨τ,j⟩
    generalize eq : below τ = i
    rcases pair (eq.trans (hs i).symm) with rfl | rfl
    · exact (e i).mpr (h i).1 x hx j
    exact (f i).mpr (h i).2 x hx j
  intro h i
  exact ⟨(e i).mp (fun x hx j => h x hx (s i,j)),
    (f i).mp (fun x hx j => h x hx (bar (s i),j))⟩

end
end ACSP.Picard.Sim.Geometric
