import ACSP.SliceFunctions

/-!
# A direct comparison with the two-variable Weil operators

The input about the local model concerns the double cover and its
operators alone. The original representation does not enter their
definition. We construct the intertwining map from a single functional.
-/
namespace ACSP.Sp
open Matrix Shear Frequency Slices Intertwining Cover Filter Topology
open scoped Matrix

variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P]

structure CharacterData (ψ : P → kˣ) where
  add : ∀ a b, ψ (a+b) = ψ a * ψ b
  lc : IsLocallyConstant ψ
  nt : ∃ y, ψ y ≠ 1
  O : Subring P
  compact : CompactSpace O
  valuation : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O
  conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O
  t : P
  nz : t ≠ 0
  lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0)

variable {ψ : P → kˣ} {V : Type*} [AddCommGroup V] [Module k V]

structure SmallRank (D : CharacterData ψ) (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) : Prop where
  smooth : ∀ x : V, IsLocallyConstant (fun g => ρ g x)
  per : LocalPeriods (ρ.comp (N (Fin 3) P).subtype)
  low : Low (ρ.comp (N (Fin 3) P).subtype) (pairing D.add)

/-- The complementary group L with its cover E. Q indexes the
Heisenberg elements. We record the operator identities needed from
the two-variable Schrödinger model, including the action of the sign. -/
structure SliceModel (ψ : P → kˣ) (i : Fin 3) (d c : P)
    (E L Q Y : Type*) [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [AddCommGroup Y] [Module k Y] where
  p : E →* L
  σ : E
  cover : Cover.Minimal p σ
  ι : L →* GroupSp (Fin 3) P
  cont : Continuous ι
  ω : E →* Y ≃ₗ[k] Y
  smooth : ∀ y, IsLocallyConstant (fun g => ω g y)
  neg : ∀ y, ω σ y = -y
  val : Y →ₗ[k] Slice i d → k
  inj : Function.Injective val
  onto : ∀ F : Slice i d → k, IsLocallyConstant F → IsCompact (Function.support F) → F ∈ val.range
  a : Q → GroupSp (Fin 3) P
  b : Q → Y ≃ₗ[k] Y
  cov : ∀ g q, ∃ r, ι (p g) * a q = a r * ι (p g) ∧ ω g * b q = b r * ω g
  ops : ∀ q v, ∃ w : Slice i d, ∃ B : Mat P, ∃ h : B.IsSymm,
    a q = upper B h * levi (slide v w) ∧
    ∀ y, val (b q y) v = (ψ (trace (point c v.val * B)) : k) * val y w
  rows : ∀ j t, ∃ q, a q = upper (Shear.row i j t) (row_symmetric _ _ _) ∧
    ∀ y u, val (b q y) u = (ψ (trace (point c u.val * Shear.row i j t)) : k) * val y u
  S : Set E
  gen : Subgroup.normalClosure (p '' S) = ⊤
  lifts : ∀ g ∈ S, ∃ B : Mat P, ∃ h : B.IsSymm, ι (p g) = upper B h ∧
    ∀ y u, val (ω g y) u = (ψ (trace (point c u.val * B)) : k) * val y u

variable {E L Q Y : Type*} [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalGroup E] [AddCommGroup Y] [Module k Y]
    [NeZero (2 : P)] [IsTopologicalRing P] [T1Space P] [IsAlgClosed k]
    {i : Fin 3} {d c : P} {D : CharacterData ψ} {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V}

theorem SliceModel.map (M : SliceModel ψ i d c E L Q Y) (R : SmallRank D ρ)
    (nc : c ≠ 0) (nd : d ≠ 0) {u : Slice i d} {l : V →ₗ[k] k}
    (hl : Functional D.add ρ l c u.val) :
    ∃ f : V →ₗ[k] Y, (∀ x, M.val (f x) = onSlice ρ l u x) ∧
      ∀ g x, f (ρ (M.ι (M.p g)) x) = M.ω g (f x) := by
  let _ := D.compact
  obtain ⟨f,eq⟩ := lift_schwartz M.val M.inj M.onto (onSlice ρ l u)
    (fun x => onSlice_lc ρ l u x (R.smooth x))
    (fun x => onSlice_compact D.add ρ l D.O D.valuation D.conductor D.nz D.lim
      nd nc hl x (R.smooth x))
  have resp := onSlice_respects D.add ρ l nd hl M.val M.inj M.a M.b M.ops f eq
  exact ⟨f,eq,fun g => slice_action D.add ρ D.nt R.per R.low nc nd M.cover M.ι M.ω
    (fun x => (R.smooth x).comp_continuous (M.cont.comp M.cover.continuous))
    M.smooth M.a M.b M.cov M.val M.inj M.rows M.S M.gen M.lifts g f resp⟩

theorem SliceModel.characteristic (M : SliceModel ψ i d c E L Q Y) (R : SmallRank D ρ)
    (ℓ : ℕ) [CharP k ℓ] (nc : c ≠ 0) (nd : d ≠ 0) (u : Slice i d)
    {x : V} (occ : freq D.add ρ (point c u.val) x) : ℓ = 2 := by
  obtain ⟨l,nz,hl⟩ := (functional _ _ _).mp occ
  obtain ⟨f,eq,equiv⟩ := M.map R nc nd (u := u) (l := l) hl
  have ne : f x ≠ 0 := by
    intro z
    apply nz
    rw [← at_start ρ l u x,← eq,z,map_zero]
    rfl
  have fixed := equiv M.σ x
  rw [M.cover.sign,map_one,map_one,M.neg] at fixed
  have z : (2 : k) • f x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact fixed
  have two : (2 : k) = 0 := (smul_eq_zero.mp z).resolve_right ne
  exact CharP.eq k (inferInstance : CharP k ℓ)
    ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two))

def basePoint (P : Type*) [Field P] : Slice 0 (1 : P) :=
  ⟨first P,by simp [first]⟩

/-- For coefficients of characteristic two the complementary Levi
acts by change of variables on the model, hence fixes evaluation
at the origin of the two free coordinates. Only this value is needed. -/
def SliceModel.AtOrigin (M : SliceModel ψ 0 1 c E L Q Y) : Prop :=
  ∀ A : GL (Fin 3) P, fixesRow A → fixesCol A →
    ∃ g, M.ι (M.p g) = levi A ∧
      ∀ y, M.val (M.ω g y) (basePoint P) = M.val y (basePoint P)

theorem SliceModel.stab (M : SliceModel ψ 0 1 c E L Q Y) (R : SmallRank D ρ)
    (nc : c ≠ 0) (origin : M.AtOrigin) : StabTrivial D.add ρ c := by
  apply stabilizer
  intro A row col x
  obtain ⟨g,act,ev⟩ := origin A row col
  by_contra ne
  have occ : freq D.add ρ (point c (first P)) (ρ (levi A) x - x) := by
    change (atFirst D.add ρ c).mkQ (ρ (levi A) x - x) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.mpr ne
  obtain ⟨l,nz,hl⟩ := (functional _ _ _).mp occ
  obtain ⟨f,eq,equiv⟩ := M.map R nc one_ne_zero (u := basePoint P) (l := l) hl
  have atZero (v : V) : M.val (f v) (basePoint P) = l v := by rw [eq,at_start]
  apply nz
  rw [map_sub,← atZero,← atZero x,← act,equiv,ev,sub_self]

end ACSP.Sp

