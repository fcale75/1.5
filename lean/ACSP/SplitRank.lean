import ACSP.SplitFactors

/-!
# Passing Proposition 4.6 to a subrepresentation at one split place

The exclusion of the indicated Levi characters is the remaining
cohomological input. All compact projections and changes of coordinates
are made in the actual local symplectic groups.
-/
namespace ACSP.Sp
open Matrix Frequency Shear Filter Topology
open scoped Matrix

variable {P k G I V : Type*} [Field P] [Field k] [Group G] [AddCommGroup V]
    [Module k V] {ψ : P → kˣ} {K : Set (Mat P)}
    [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T2Space P]

theorem smooth_change (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (sm : ∀ x, IsLocallyConstant (fun h => ρ h x)) (x : V) (U : Mat P) :
    ∀ᶠ A in 𝓝 (1 : Mat P), ρ (levi (changeBasis U A)) x = x := by
  let y := ρ (levi (asUnit U)⁻¹) x
  filter_upwards [levi_near ρ y (sm y)] with B hb
  obtain ⟨A,rfl,fix⟩ := hb
  unfold changeBasis
  rw [asUnit_eq,map_mul,map_mul,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    show ρ (levi A) (ρ (levi (asUnit U)⁻¹) x) = y from fix]
  unfold y
  rw [← LinearEquiv.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  rfl

namespace Factors

variable (J : Factors P G I) (ρ : G →* V ≃ₗ[k] V)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

omit [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T2Space P] in
theorem frequency_in_image {t : P} (units : ∀ n, ∀ X ∈ K, IsUnit (g t n X))
    (i : I) {M : Mat P} {x : V} (occ : freq add (ρ.comp (J.j i)) M x) :
    Occurs (ρ.comp ((J.places k).N i).subtype) ((J.coordinates add units).char i M) x := by
  obtain ⟨l,nz,hl⟩ := (functional _ _ _).mp occ
  apply (functional _ _ _).mpr
  refine ⟨l,nz,?_⟩
  intro a y
  obtain ⟨b,rfl⟩ := (J.shearEquiv k i).surjective a
  change l (ρ (J.j i b.val) y) =
    (traceChar add M ((J.shearEquiv k i).symm (J.shearEquiv k i b)) : k) * l y
  rw [MulEquiv.symm_apply_apply]
  exact hl b y

omit [ContinuousInv₀ P] in
theorem averaging {t : P} (units : ∀ n, ∀ X ∈ K, IsUnit (g t n X))
    (lc : IsLocallyConstant ψ) (m : ℕ) (mk : (m : k) ≠ 0)
    (lim : Tendsto (fun r : ℕ => (m : P)^r) atTop (𝓝 0))
    (sm : ∀ i x, IsLocallyConstant (fun h => ρ (J.j i h) x))
    (i : I) (M : Mat P) (T : Set (Mat P)) (cp : IsCompact T) :
    ∃ H : Subgroup ((J.places k).N i), (∀ B ∈ T, (J.coordinates add units).shear i B ∈ H) ∧
      CanAverage ρ i ((J.coordinates add units).char i M) H :=
  enclose add (J.shearEquiv k i) (ρ.comp ((J.places k).N i).subtype)
    lc M m mk lim (fun x => (sm i x).comp_continuous continuous_subtype_val) T cp

theorem choose [Fintype I] [NeZero (2 : P)] [IsAlgClosed k]
    (t : ℕ) (ht : (t : P) ≠ 0) (tk : (t : k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0))
    (compact : IsCompact K) (units : ∀ n, ∀ X ∈ K, IsUnit (g (t : P) n X))
    (lc : IsLocallyConstant ψ) (sm : ∀ i x, IsLocallyConstant (fun h => ρ (J.j i h) x))
    (exclude : Exclusion ρ (J.coordinates add units)) (v : V) (nz : v ≠ 0) :
    ∃ i : I, ∃ W : Submodule k V, W ≠ ⊥ ∧
      ∃ stable : ∀ g y, y ∈ W → ρ g y ∈ W,
      ∀ x : W, ∀ M : Mat P, M.IsSymm →
        freq add ((Shear.restrict ρ W stable).comp (J.j i)) M x → M.rank ≤ 1 := by
  obtain ⟨i,W,ne,stable,rank⟩ := rank_bound ρ (J.coordinates add units) ht lim compact lc add
    (fun i M _ => J.averaging ρ add units lc t tk lim sm i M)
    (fun i U _ x => smooth_change (ρ.comp (J.j i)) (sm i) x U) exclude v nz
  refine ⟨i,W,ne,stable,?_⟩
  intro x M sym occ
  apply rank _ x.property M sym
  apply J.frequency_in_image ρ add units i
  let μ := (ρ.comp (J.j i)).comp (N (Fin 3) P).subtype
  have per : LocalPeriods μ := periods_of_smooth μ t tk (shrink lim)
    (fun y => (sm i y).comp_continuous continuous_subtype_val)
  exact (exact_inclusion μ (fun a b => (commute a b).map μ) per
    (((Shear.restrict ρ W stable).comp (J.j i)).comp (N (Fin 3) P).subtype)
    W.subtype Subtype.val_injective (fun _ _ => rfl) (traceChar add M) x).mp occ

end Factors
end ACSP.Sp
