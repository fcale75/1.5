import ACSP.SurfaceLevel

/-!
# From cohomology and local compatibility to the unitary tower

For each level away from the prime, the component map and exclusion
of the specified principal series suffice. The matrix and averaging
arguments use the explicit local split group.
-/
namespace ACSP.Picard.Sim
open Depth Levels Arithmetic
noncomputable section

variable {t q : ℕ} [Fact t.Prime] {I A k Γ : Type} [Group A] [TopologicalSpace A]
    [Field k] [Group Γ] {d : Γ →* A} {ι : J t I q →* A}

structure Surface (k : Type) [Field k] (d : Γ →* A) (ι : J t I q →* A)
    (U : OpenSubgroup A) where
  V : Type
  [addV : AddCommGroup V]
  [coeff : Module k V]
  ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V
  exclusion : NoDistinct ρ (upper ℚ_[t] I) diag (K t I) (direction (t := t) ℚ_[t] q)
  component : Component d U ι ρ

/-- Each choice of level away from t has its own tower at t. -/
def Cohomology (k : Type) [Field k] (d : Γ →* A) (ι : J t I q →* A) : Prop :=
  ∃ L : ComponentLevels (awayLevel ι), ∀ U ∈ L.good, Nonempty (Surface k d ι U)

set_option maxHeartbeats 900000 in
theorem Cohomology.tower [IsTopologicalGroup A] [T2Space A] [TotallyDisconnectedSpace A]
    [Finite I] (C : Cohomology k d ι) (tk : (t:k) ≠ 0)
    {U : OpenSubgroup A} (cp : IsCompact (U : Set A)) (dense : DenseRange d) :
    Nonempty (Tower k (p d U) ι (M t I q) (padic_nz t) PadicInt.toZMod) := by
  obtain ⟨L,cover⟩ := C
  obtain ⟨onto,op,proper⟩ := properties d U cp dense
  refine ⟨⟨?_⟩⟩
  intro χ f nf ef
  obtain ⟨U₁,h,F,hF⟩ := L.realize op proper onto f
  obtain ⟨S⟩ := cover U₁ h
  obtain @⟨V,_,_,ρ,spec,r⟩ := S
  obtain ⟨v,ne,eig⟩ := r.lift cp dense tk (L.contains U₁ h) F hF nf ef
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  refine ⟨{
    G := GroupAt ℚ_[t] I
    B := ℚ_[t]ˣ
    T := Torus ℚ_[t] I
    V := V
    P := P t I q
    U := upper ℚ_[t] I
    compact := compact (invertible t q)
    disconnected := disconnected (invertible t q)
    D := D t I q
    τ := diag
    K := K t I
    δ := direction ℚ_[t] q
    j := inclusion t I q
    ρ := ρ
    split := data t I q
    inclusion := included t I q
    orders := orders (invertible t q) tk (padic_lim t)
    exclusion := spec
    v := v.val
    nz := ne
    level := fun i X => v.property _ (next_block i X)
    eigen := eig
  }⟩

end
end ACSP.Picard.Sim
