import ACSP.DepthRationalFirst

/-! # Rational conjugations preserving the discrete level

The rational points of the level are dense in the corresponding
open subgroup. The away condition alone is then preserved because
the entire local factor is available.
-/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U
variable {π : Pˣ} (mem : π.val ∈ O) (n : ℕ)
local notation "L" => subgroup I D.int (O.pow_mem mem n) (pow_ne_zero n π.ne_zero)
local notation "A₀" => D.atSubgroup (OpenSubgroup.toSubgroup (L))
local notation "H₀" => Subgroup.comap (Π) (A₀)
local notation "Γ₀" => D.gamma mem n
variable (s : S) (pres : ∀ x : D.gamma mem n, s⁻¹ * x.val * s ∈ D.gamma mem n)
local notation "s₀" => j δ U s
local notation "z₀" => D.place.proj (δ s)

include pres in
theorem stabilizes_level (g : G) (hg : g ∈ (A₀)) : (δ s)⁻¹ * g * δ s ∈ (A₀) := by
  let B : OpenSubgroup G := ⟨A₀,D.level_open mem n⟩
  let f : B.toSubgroup → G := fun b => (δ s)⁻¹ * b.val * δ s
  have c : Continuous f := (continuous_const.mul continuous_subtype_val).mul continuous_const
  have h : Set.range (atLevel δ B.toSubgroup) ⊆ f ⁻¹' (B : Set G) := by
    rintro _ ⟨a,rfl⟩
    change (δ s)⁻¹ * δ a.val * δ s ∈ B
    rw [← map_inv,← map_mul,← map_mul]
    exact pres a
  exact closure_minimal h (B.isClosed.preimage c)
    (dense_atLevel D.dense B.isOpen ⟨g,hg⟩)

include pres in
theorem stabilizes_away (g : G) (hg : g ∈ D.B) : (δ s)⁻¹ * g * δ s ∈ D.B := by
  let a := D.place.incl (D.place.proj g)
  have ha : a ∈ D.B := D.whole _
  have h : g * a⁻¹ ∈ (A₀) := by
    refine ⟨D.B.mul_mem hg (D.B.inv_mem ha),?_⟩
    change D.place.proj (g * a⁻¹) ∈ (L)
    unfold a
    rw [map_mul,map_inv,D.place.left,mul_inv_cancel]
    exact (L).one_mem
  have b := (D.stabilizes_level mem n s pres _ h).1
  change (δ s)⁻¹ * D.place.outside g * δ s ∈ D.B at b
  rw [mul_assoc] at b
  have eq : D.place.outside ((δ s)⁻¹ * g * δ s) ∈ D.B := by
    rw [map_mul,map_mul,map_inv]
    change (δ s * (D.place.incl (z₀))⁻¹)⁻¹ * _ * (δ s * (D.place.incl (z₀))⁻¹) ∈ D.B
    simp only [mul_inv_rev,inv_inv,mul_assoc]
    exact D.B.mul_mem (D.whole _) (by
      rw [← mul_assoc (D.place.outside g),← mul_assoc]
      exact D.B.mul_mem b (D.B.inv_mem (D.whole _)))
  let x := (δ s)⁻¹ * g * δ s
  change x * (D.place.incl (D.place.proj x))⁻¹ ∈ D.B at eq
  have e := D.B.mul_mem eq (D.whole (D.place.proj x))
  rwa [inv_mul_cancel_right] at e

end Tower
end
end ACSP.Sp.Parameter.Depth
