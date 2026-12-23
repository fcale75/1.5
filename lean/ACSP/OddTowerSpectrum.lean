import ACSP.OddTowerPeriod
import ACSP.OddTowerLocalRank

/-! # The rank bound gives detection by nonzero columns -/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency Filter Topology
open scoped Matrix

variable {I P k V G C : Type*} [Fintype I] [DecidableEq I] [Field P] [Field k]
    [AddCommGroup V] [Module k V] [Group G] {ψ : P → kˣ}

section
variable [NeZero (2 : P)] [IsAlgClosed k] (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V)

theorem row_functional (nt : ∃ y, ψ y ≠ 1)
    (per : LocalPeriods (ρ.comp (N I P).subtype))
    (low : Low (ρ.comp (N I P).subtype) (pairing (I := I) add))
    {c : P} (nc : c ≠ 0) {u : (I → P)} {i : I} (ni : u i ≠ 0)
    (l : V →ₗ[k] k)
    (roweq : ∀ j a x, l (ρ (upper (testRow i j a) (row_symmetric _ _ _)) x) =
      (ψ (trace (point c u * testRow i j a)) : k) * l x)
    (B : Matrix I I P) (sym : B.IsSymm) (x : V) :
    l (ρ (upper B sym) x) = (ψ (trace (point c u * B)) : k) * l x := by
  let μ := ρ.comp (N I P).subtype
  let M := point c u
  let χ := traceChar add M
  let H := transforms μ χ l
  have sm : M.IsSymm := by
    ext a b
    simp only [M,point,transpose_apply,of_apply]
    ring
  have r : M.rank ≤ 1 := by
    have e : M = vecMulVec (c • u) u := by ext a b; rfl
    rw [e]
    exact rank_vecMulVec_le _ _
  have diag : M i i ≠ 0 := mul_ne_zero (mul_ne_zero nc ni) ni
  have rows (j) (a : P) : ∃ h : H, H.subtype h = (pairing (I := I) add).shear (testRow i j a) := by
    exact ⟨⟨n _ (row_symmetric i j a),roweq j a⟩,(shear_eq add _ (row_symmetric i j a)).symm⟩
  have le : relations μ χ ≤ l.ker := by
    change relations μ ((pairing (I := I) add).char M) ≤ l.ker
    rw [← partial_eq_full μ (pairing (I := I) add) (fun a b => (commute a b).map μ) per add nt low
      sm r i diag H.subtype rows]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,v⟩,rfl⟩
    change l (μ h.val v - (χ h.val : k) • v) = 0
    rw [map_sub,map_smul,smul_eq_mul,h.property,sub_self]
  have z : l (ρ (upper B sym) x - (ψ (trace (M * B)) : k) • x) = 0 :=
    le (Submodule.subset_span ⟨(n B sym,x),rfl⟩)
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z


end

section
variable [IsAlgClosed k] (ρ : G →* V ≃ₗ[k] V)
omit [DecidableEq I] in
/-- Nonzero rank-one frequencies detect all vectors, provided the
shear group has no nonzero fixed vector. -/
theorem nonzero_frequency (A : Pairing I G ψ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (onto : ∀ g, ∃ B : Matrix I I P, B.IsSymm ∧ A.shear B = g)
    (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ) (low : Low ρ A)
    (fixed : ∀ x : V, (∀ a : G, ρ a x = x) → x = 0)
    (c : C → P) (reps : ∀ a : P, a ≠ 0 → ∃ l u, u ≠ 0 ∧ a = c l * u^2)
    (x : V) (nz : x ≠ 0) :
    ∃ l, ∃ u : I → P, u ≠ 0 ∧ Occurs ρ (A.char (point (c l) u)) x := by
  obtain ⟨a,move⟩ := not_forall.mp (mt (fixed x) nz)
  obtain ⟨χ,freq,ne⟩ := detects_motion ρ comm per x a move
  obtain ⟨M,sym,rank,rfl⟩ := low χ x freq
  have nm : M ≠ 0 := by
    intro h
    obtain ⟨B,hB,rfl⟩ := onto a
    exact ne (by rw [A.formula _ _ hB,h,Matrix.zero_mul,trace_zero,Duality.zero add])
  obtain ⟨l,u,nu,eq⟩ := rank_one rank sym nm c reps
  have same : M = point (c l) u := Matrix.ext eq
  exact ⟨l,u,nu,same ▸ freq⟩


end

variable [TopologicalSpace P] {D : CharacterData ψ} {ρ : GroupSp I P →* V ≃ₗ[k] V}
    {a : C → P}

structure Spectrum (D : CharacterData ψ) (ρ : GroupSp I P →* V ≃ₗ[k] V) : Prop where
  smooth : ∀ x, IsLocallyConstant (fun g => ρ g x)
  per : LocalPeriods (ρ.comp (N I P).subtype)
  low : Low (ρ.comp (N I P).subtype) (pairing D.add)

variable [IsTopologicalRing P]
theorem of_rank_bound [NeZero (2 : P)] (D : CharacterData ψ) (ρ : GroupSp I P →* V ≃ₗ[k] V)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0))
    (smooth : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (rank : ∀ x M, M.IsSymm → frequency D.add ρ M x → M.rank ≤ 1) : Spectrum D ρ := by
  let _ := D.compact
  let μ := ρ.comp (N I P).subtype
  have lc (x : V) : IsLocallyConstant (fun g => μ g x) :=
    (smooth x).comp_continuous continuous_subtype_val
  refine ⟨smooth,periods_of_smooth μ t tk (shrink lim) lc,?_⟩
  intro χ x occ
  obtain ⟨M,sym,rfl⟩ := all_characters D.add D.O D.lc D.nt D.conductor D.nz D.lim χ
    (smooth_of_occurs μ occ (lc x))
  exact ⟨M,sym,rank x M sym occ,rfl⟩



theorem Spectrum.detect [IsAlgClosed k] (R : Spectrum D ρ)
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (reps : ∀ b : P, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = a j * t^2)
    (x : V) (nz : x ≠ 0) :
    ∃ j u, u ≠ 0 ∧ frequency D.add ρ (point (a j) u) x := by
  let μ := ρ.comp (N I P).subtype
  have no (v : V) (hv : ∀ h, μ h v = v) : v = 0 :=
    fixed v (fixed_by_shears ρ D.nz D.lim v (R.smooth v) (fun B h => hv (n B h)))
  exact nonzero_frequency μ (pairing D.add) D.add (onto D.add)
    (fun g h => (commute g h).map μ) R.per R.low no a reps x nz


end ACSP.Sp.PlaneTest
