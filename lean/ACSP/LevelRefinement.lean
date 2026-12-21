import ACSP.ChevalleyUnits
import ACSP.ClassLevels

/-! # Refining a product level by congruences on its reduced norms -/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line Topology Filter NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F A T P : Type} [Field F] [NumberField F]
    [Group A] [TopologicalSpace A]
    [Group T] [TopologicalSpace T] [Field P]
    {ν : A →* 𝔸ᶠ[F]ˣ} {Γ : Subgroup A} {Δ : Subgroup T} {e : T →* A}
    {O : Subring P} {c d : Pˣ} {i : SL P →* T} {ε : A → Bool}

/-- Compact open levels with a common full factor at p. -/
structure ProductLevels (O : Subring P) (ν : A →* 𝔸ᶠ[F]ˣ) (e : T →* A)
    (i : SL P →* T) (c d : Pˣ) (ε : A → Bool) where
  p : HeightOneSpectrum (𝓞 F)
  π : A →* GL (Fin 2) P
  j : GL (Fin 2) P →* A
  atSL : ∀ g, j (SpecialLinearGroup.toGL (twist c g)) = e (i g)
  one : ∀ t, (π (e t)).val.det = 1
  support : ∀ g, Supported p (ν (j g))
  good : Set (OpenSubgroup A)
  compact : ∀ V ∈ good, IsCompact (V : Set A)
  full : ∀ V ∈ good, FullAt O e i c d ε V.toSubgroup π
  common : ∀ U ∈ good, ∀ V ∈ good, ∀ x ∈ U, j (π x) ∈ V
  away : ∀ B ∈ 𝓝 (1:A), ∃ V ∈ good, ∀ x ∈ V, x * (j (π x))⁻¹ ∈ B

namespace ProductLevels
variable (L : ProductLevels O ν e i c d ε) (C : NormKernel ν Γ Δ e)
    (ct : Continuous ν) (ch : Chevalley F)
    (rat : ∀ y ∈ Γ.map ν, ∃ a, (data F).δ a = y)
    (sc : ∀ a : (𝓞 F)ˣ, ∃ z ∈ C.K, z ∈ Γ ∧ ν z = ((data F).δ (globalUnit F a))^2)

include ct ch rat sc in
theorem units (V : OpenSubgroup A) (hV : V ∈ L.good) (n : ℕ) (ne : n ≠ 0) :
    ∃ U ∈ L.good, U ≤ V ∧ ∀ y ∈ Γ.map ν, y ∈ U.toSubgroup.map ν →
      ∃ z ∈ C.K, z ∈ Γ ∧ y = (ν z)^n := by
  obtain ⟨W,hW,test⟩ := ch.away L.p (2*n) (by positivity)
  have near : ν ⁻¹' W ∈ 𝓝 (1:A) := ct.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hW)
  obtain ⟨U,hU,small⟩ := L.away _ (inter_mem (V.isOpen.mem_nhds V.one_mem) near)
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    simpa using V.mul_mem (small x hx).1 (L.common U hU V hV x hx)
  intro y hy hu
  obtain ⟨a,rfl⟩ := rat y hy
  obtain ⟨b,rfl⟩ := unit_of_compact ct (L.compact U hU) hu
  obtain ⟨x,hx,he⟩ := hu
  obtain ⟨r,rfl⟩ := test b _ (show ν (x * (L.j (L.π x))⁻¹) ∈ W from (small x hx).2)
    _ (L.support (L.π x)) (by rw [map_mul,map_inv,inv_mul_cancel_right,he])
  obtain ⟨z,hz,hg,h⟩ := sc r
  exact ⟨z,hz,hg,by rw [h,map_pow,map_pow,pow_mul]⟩

def levels : SplitLevels O C i c d ε where
  π := L.π
  j := L.j
  atSL := L.atSL
  one := L.one
  good := L.good
  full := L.full
  away := L.away
  units := L.units C ct ch rat sc

end ProductLevels
end
end ACSP.ClassSet
