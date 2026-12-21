import ACSP.RationalSimilitudes
import ACSP.FrameTower

/-!
# The cohomology model on actual cosets

With the level away from t fixed, take X to be the cosets of that
level in the group away from t. The action on X comes from the rational
diagonal. The principal-series exclusion in this description concerns these
cosets and the specified action at t.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology
open scoped Matrix
noncomputable section
variable {I A T B R k : Type} [Group A] [TopologicalSpace A] [Group T] [Group B]
    [Group R] [Field k] {t q : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

namespace Cosets
variable {Γ : Subgroup B} (δ : Γ →* T) (r : B →* GroupAt ℚ_[t] I) (K : Subgroup T)

abbrev left : MulAction Γ (T ⧸ K) := MulAction.compHom _ δ

def lattice (q : ℕ) : Subgroup B :=
  ((K.comap δ ⊓ (fullLevel t I q).comap (r.comp Γ.subtype))).map Γ.subtype

theorem mem (q : ℕ) (x : B) :
    x ∈ lattice δ r K q ↔ ∃ h : x ∈ Γ, δ ⟨x,h⟩ ∈ K ∧ r x ∈ fullLevel t I q := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  rintro ⟨hx,hk,hr⟩
  exact ⟨⟨_,hx⟩,⟨hk,hr⟩,rfl⟩

theorem lattice_le (q : ℕ) : lattice δ r K q ≤ Γ := Subgroup.map_subtype_le _

theorem fixes (γ : Γ) :
    let _ : MulAction Γ (T ⧸ K) := left δ K
    γ • (QuotientGroup.mk 1 : T ⧸ K) = QuotientGroup.mk 1 ↔ δ γ ∈ K := by
  change (QuotientGroup.mk (δ γ * 1) : T ⧸ K) = QuotientGroup.mk 1 ↔ _
  rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]

def Free : Prop :=
  let _ : MulAction Γ (T ⧸ K) := left δ K
  ∀ n (x : T ⧸ K) (a : G) (γ : Γ), γ • x = x →
    a⁻¹ * r γ.val * a ∈ fullLevel t I n → IsOfFinOrder γ → γ = 1

theorem free_split {E : Type} [Field E] {Λ : Subgroup (Pairs E)}
    (δ : Λ →* T) (σ : I → E →+* ℚ_[t]) (C : I → GL (Fin 3) ℚ_[t]) (i : I) :
    Free δ (atSplit σ C) K := by
  intro n x a γ _ hg fin
  obtain ⟨m,pos,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  have h : IsOfFinOrder γ.val := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m,pos,by rw [← Subgroup.coe_pow,eq,Subgroup.coe_one]⟩
  exact Subtype.ext (split_torsion σ C i a _ h hg)

structure SpectralInput (k : Type) [Field k] where
  spectral : Free δ r K →
    let _ : MulAction Γ (T ⧸ K) := left δ K
    let M := Ball.tower (r.comp Γ.subtype) (T ⧸ K) k
    PrincipalExclusion M.ρ

variable {d : R →* A} {U : OpenSubgroup A} {f : R →* B} {ι : J t I q →* A}

theorem cohomology (free : Free δ r K) (s : SpectralInput δ r K k)
    (rep : ∀ h γ, (ι h)⁻¹ * d γ ∈ U → ∃ a : Γ, a.val = f γ ∧ δ a ∈ K ∧
      (inclusion t I q h)⁻¹ * r a.val ∈ fullLevel t I q) :
    Nonempty (BallCohomology k d U f (lattice δ r K q) ι) := by
  let _ : MulAction Γ (T ⧸ K) := left δ K
  let D : Ball.Orbit d U f (lattice δ r K q) ι := {
    Γ := Γ
    X := T ⧸ K
    τ := r.comp Γ.subtype
    x := QuotientGroup.mk 1
    le := lattice_le _ _ _ _
    stab := by
      intro γ
      have eq : γ • (QuotientGroup.mk 1 : T ⧸ K) = QuotientGroup.mk 1 ↔ δ γ ∈ K :=
        fixes δ K γ
      rw [mem,eq]
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨γ.property,h⟩⟩
    representative := by
      intro h γ cond
      obtain ⟨a,ha,away,loc⟩ := rep h γ cond
      exact ⟨a,ha,(fixes δ K a).mpr away,loc⟩ }
  exact ⟨{ orbit := D, spectral := fun _ => s.spectral free }⟩

end Cosets

end
end ACSP.Picard.Sim
