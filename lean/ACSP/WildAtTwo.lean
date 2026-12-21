import ACSP.OddExtension
import ACSP.LinesAtDepth

/-!
# Wild inertia and the quadratic square root

Use two properties of wild inertia at a place above two. Every
finite continuous quotient has 2-power order. The normalized
valuation of an element fixed by wild inertia has odd denominator.
The second property forces an interchange when the radicand has
odd valuation. The first makes its image central.
-/
namespace ACSP.TwoLines
open Matrix IsDiscreteValuationRing
open scoped Matrix
noncomputable section

variable {W G k R S Ω A : Type} [Group W] [Group G] [Field k]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field Ω] [Algebra R Ω]
    [CommRing S] [Algebra R S]
    {ε : Quadratic G} {j : W →* G} {I : Subgroup W}
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : G →* GL (Fin 2) k}

structure TameValues (τ : W →* (Ω ≃ₐ[R] Ω)) (I : Subgroup W) where
  v : Ω → ℚ
  square : ∀ z, v (z^2) = 2*v z
  norm : ∀ a, v (algebraMap R Ω a) = ((addVal R a).toNat : ℚ)
  tame : ∀ z, (∀ g ∈ I, τ g z = z) → ∃ d b : ℤ, Odd d ∧ d * v z = b

theorem QuadraticData.wild (D : QuadraticData S τ ε j) (V : TameValues τ I) :
    ∃ w ∈ I, ε (j w) ≠ 1 := by
  by_contra! unram
  obtain ⟨d,b,odd,eq⟩ := V.tame D.t (fun g h => (D.character g).mp (unram g h))
  have h : (d : ℚ) * ((addVal R D.a).toNat : ℚ) = 2 * (b : ℚ) := by
    rw [← V.norm,← D.root,V.square,mul_left_comm,eq]
  have e : d * ((addVal R D.a).toNat : ℤ) = 2 * b := by exact_mod_cast h
  have ho := odd.mul ((Int.odd_coe_nat _).mpr D.odd)
  rw [e] at ho
  exact Int.not_even_iff_odd.mpr ho (even_two_mul _)

variable [TopologicalSpace W] [TopologicalSpace G]

def ProTwo (I : Subgroup W) : Prop :=
  ∀ N : Subgroup I, N.Normal → IsOpen (N : Set I) → ∃ n : ℕ, N.index = 2^n

theorem ProTwo.power (pro : ProTwo I) (ct : Continuous j) (lc : IsLocallyConstant ρ)
    (g : W) (hg : g ∈ I) : ∃ n : ℕ, ρ (j g) ^ (2^n) = 1 := by
  let f := (ρ.comp j).comp I.subtype
  have cont : IsLocallyConstant f := lc.comp_continuous (ct.comp continuous_subtype_val)
  obtain ⟨n,eq⟩ := pro f.ker f.normal_ker (cont.isOpen_fiber 1)
  have h := MonoidHom.mem_ker.mp (f.ker.pow_index_mem ⟨g,hg⟩)
  rw [map_pow,eq] at h
  exact ⟨n,h⟩

variable [CharP k 2] [IsDomain S] [IsDiscreteValuationRing S]
    [CommRing A] [Algebra R A] [Module.Finite R A] {B : GL (Fin 2) k}

theorem Sign.split_obstruction (s : Sign (basisChange ρ B) ε) (lc : IsLocallyConstant ρ)
    (det : ∀ g, (ρ g).val.det = 1) (ct : Continuous j)
    (normal : I.Normal) (pro : ProTwo I) (V : TameValues τ I)
    (D : QuadraticData S τ ε j) (C : Coordinates A τ ρ j) : False := by
  obtain ⟨w,hw,swap⟩ := D.wild V
  obtain ⟨E⟩ := D.extension swap
  exact s.no_flat det normal (pro.power ct lc) hw swap C E

end
end ACSP.TwoLines
