import ACSP.PicardExclusion
import ACSP.DistinctQuotient

/-!
# Geometric and spectral hypotheses for the unitary groups

The component supplies a smooth representation with no cyclic
quotient of the specified principal-series type. The local argument
uses only that exclusion and the comparison on the component.
-/
namespace ACSP.Picard
open Kernel Frequency Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {F k : Type*} [Field F] [Field k] {I : Type} {E A L : Type*}
    [Group E] [Group A] [Group L] [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace F] [TopologicalSpace L] {O : Subring F} {t q : ℕ} [Fact t.Prime]
    {p : E →* A} {ι : L →* A} {M : Depth.Level O I t (2*q) L}
    {ht : (t:F) ≠ 0} {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}

structure TowerWitness (k : Type*) [Field k] (M : Depth.Level O I t (2*q) L)
    (χ : L →* kˣ) where
  G : Type
  B : Type
  T : Type
  V : Type
  [groupG : Group G]
  [groupB : CommGroup B]
  [groupT : CommGroup T]
  [addV : AddCommGroup V]
  [coeff : Module k V]
  [topG : TopologicalSpace G]
  [topT : TopologicalSpace T]
  P : Subgroup G
  U : Subgroup G
  [principal : IsTopologicalGroup P]
  [compact : CompactSpace P]
  [disconnected : TotallyDisconnectedSpace P]
  D : Blocks P ((t:O)^(q+1)) I (Fin 3) B
  τ : T →* G
  K : Set G
  δ : I → Fin 3 → ZMod t → T
  j : L →* G
  ρ : G →* V ≃ₗ[k] V
  split : SplitData D U τ K δ
  inclusion : Inclusion D M j
  orders : ∀ H : OpenNormalSubgroup P, (Nat.card (P ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0
  exclusion : NoDistinct ρ U τ K δ
  v : V
  nz : v ≠ 0
  level : ∀ i X, ρ (D.block i ((t:O)^(q+1) • X)).val v = v
  eigen : Eigen (ρ.comp j) χ v

/-- The level away from t may be chosen separately for each character. -/
structure Tower (k : Type*) [Field k] (p : E →* A) (ι : L →* A) (M : Depth.Level O I t (2*q) L)
    (ht : (t:F) ≠ 0) (r : O →+* ZMod t) : Prop where
  realize : ∀ (χ : L →* kˣ) (f : Kernel.V ((M.image ht r ι).comap p) k),
    f ≠ 0 → Levels.CharacterAt p (M.image ht r ι) ι χ f → Nonempty (TowerWitness k M χ)

variable [NeZero (2 : ZMod t)] [Fintype I] [IsAlgClosed k]
    [IsTopologicalRing F] [CompactSpace O] [T2Space F] [CompactSpace L]
    [IsTopologicalGroup E] [IsTopologicalGroup A]
    [TotallyDisconnectedSpace E] [TotallyDisconnectedSpace A]

theorem Tower.exclude (tower : Tower k p ι M ht r) (H : Conductor (t:O) r ψ ψ₀)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O) (full : FullSL M) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:F)^n) atTop (𝓝 0))
    (onto : Function.Surjective p) (proper : IsProperMap p) (op : IsOpenMap p)
    (ct : Continuous ι) (v : Kernel.V p.ker k)
    (eig : Eigen ((adelicV k onto (ker_inner p)).comp ι) (M.character ht H.add H.trivial) v) :
    v = 0 := by
  by_contra nv
  obtain ⟨f,nf,ef⟩ := M.at_component ht H tk lim onto proper op ct nv eig
  obtain ⟨w⟩ := tower.realize _ f nf ef
  obtain @⟨G,B,T,X,_,_,_,_,_,_,_,P,U,_,_,_,D,τ,K,δ,j,ρ,S,inc,orders,spec,y,ny,lev,ey⟩ := w
  exact ny (S.exclude_from_quotients H val orders spec ht M full inc lev ey)

end ACSP.Picard
