import ACSP.ConnectedLevel

/-!
# Lemma 4.4 for the kernel character space

The comparison map represents extension by zero from the connected
component at the prescribed t-level, with level away from t allowed
to shrink. Its hypotheses concern all degree-one classes and all
translations, independently of the eigencharacter to be excluded.
-/
namespace ACSP.Picard
open Kernel Filter Topology Frequency
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {G I W : Type} {B F k V T Z L E A : Type*} [Group L] [TopologicalSpace L] [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [CommGroup T] [CommRing Z] [Module Z V]
    [TopologicalSpace G] [TopologicalSpace T] [Group W] [TopologicalSpace W]
    {P U : Subgroup G} {τ : T →* G} {K : Set G}
    {O : Subring F} {t q : ℕ} [Fact t.Prime] [NeZero (2 : ZMod t)]
    {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    {D : Blocks P ((t:O)^(q+1)) I (Fin 3) B} {δ : I → Fin 3 → ZMod t → T}
    [Group E] [Group A] [TopologicalSpace E] [TopologicalSpace A]
    {p : E →* A} {ι : L →* A} {j : L →* G}
    {ρ : G →* V ≃ₗ[k] V} {θ : (T →* kˣ) → Z →+* k}
    {N : I → Subgroup W} {α : (T →* kˣ) → I → Fin 3 → W →* kˣ}

structure ComponentMap (D : Blocks P ((t:O)^(q+1)) I (Fin 3) B)
    (ρ : G →* V ≃ₗ[k] V) (p : E →* A) (R : Subgroup A) (ι : L →* A) (j : L →* G) where
  extend : Kernel.V (R.comap p) k →ₗ[k] V
  inj : Function.Injective extend
  level : ∀ i X f, ρ (D.block i ((t:O)^(q+1) • X)).val (extend f) = extend f
  action : ∀ h g, p g = ι h → ∀ f f' : Kernel.V (R.comap p) k,
    (∀ x y : R.comap p, y.val = g⁻¹ * x.val * g → f.val y = f'.val x) →
      ρ (j h) (extend f) = extend f'

omit [TopologicalSpace L] [TopologicalSpace G] [Fact t.Prime] [NeZero (2 : ZMod t)]
    [TopologicalSpace A] in
theorem ComponentMap.transfer {R : Subgroup A} (C : ComponentMap D ρ p R ι j)
    (onto : Function.Surjective p) {χ : L →* kˣ} {f : Kernel.V (R.comap p) k}
    (eig : Levels.CharacterAt p R ι χ f) : Eigen (ρ.comp j) χ (C.extend f) := by
  intro h
  obtain ⟨g,e⟩ := onto (ι h)
  rw [← map_smul]
  exact C.action h g e f _ (eig h g e)

variable [TopologicalSpace F] [IsTopologicalRing F] [CompactSpace O] [T2Space F]
    [CompactSpace L] [IsTopologicalGroup E] [IsTopologicalGroup A]
    [TotallyDisconnectedSpace E] [TotallyDisconnectedSpace A]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [Fintype I] [IsAlgClosed k] [IsTopologicalGroup W]
    [∀ i, (N i).Normal] [∀ i, CompactSpace (N i)] [∀ i, TotallyDisconnectedSpace (N i)]

theorem SplitData.picard (S : SplitData D U τ K δ) (H : Conductor (t:O) r ψ ψ₀)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (orders : ∀ M : OpenNormalSubgroup P,
      (Nat.card (P ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (wild : ∀ i, ∀ M : OpenNormalSubgroup (N i),
      (Nat.card (N i ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (spec : Spectral ρ U τ K δ N α θ) (ht : (t:F) ≠ 0)
    (M : Depth.Level O I t (2*q) L) (full : FullSL M)
    (inc : Inclusion D M j) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:F)^n) atTop (𝓝 0))
    (onto : Function.Surjective p) (proper : IsProperMap p) (op : IsOpenMap p)
    (ct : Continuous ι) (C : ComponentMap D ρ p (M.image ht r ι) ι j)
    (v : Kernel.V p.ker k)
    (eig : Eigen ((adelicV k onto (ker_inner p)).comp ι) (M.character ht H.add H.trivial) v) :
    v = 0 := by
  by_contra nv
  obtain ⟨f,nf,ef⟩ := M.at_component ht H tk lim onto proper op ct nv eig
  have zero := S.exclude_unitary H val orders wild spec ht M full inc
    (fun i X => C.level i X f) (C.transfer onto ef)
  exact nf (C.inj (zero.trans (map_zero _).symm))

end ACSP.Picard
