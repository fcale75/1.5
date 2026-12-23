import ACSP.OddTowerSpectrum

/-!
# Recovering the full action from a single transverse slice direction

Upper shears and the coordinate exchanges generate the group. For each
exchange it suffices to compare locally constant functions where one
other specified coordinate is nonzero.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Filter Topology
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {P : Type*} [Field P]

def blocks (D : Matrix I I P) := fromBlocks (1-D) (-D) D (1-D)

theorem blocks_disjoint {A B : Matrix I I P} (h : A * B = 0) :
    blocks A * blocks B = blocks (A+B) := by
  unfold blocks
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,h,
    Matrix.one_mul,Matrix.mul_one,neg_zero,sub_zero,add_zero,fromBlocks_inj]
  repeat' first | constructor | abel

theorem generate_exchanges {H : Subgroup (GroupSp I P)}
    (up : ∀ B : Matrix I I P, ∀ h : B.IsSymm, upper B h ∈ H)
    (ex : ∀ j, exchange P j ∈ H) : H = ⊤ := by
  let D := fun j : I => (single j j 1 : Matrix I I P)
  have sub (s : Finset I) : ∃ g ∈ H, g.val = blocks (∑ j ∈ s, D j) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,H.one_mem,?_⟩
      change (1 : Matrix (I ⊕ I) (I ⊕ I) P) = _
      simp [blocks,fromBlocks_one]
    | @insert i s hi ih =>
      obtain ⟨g,hg,eq⟩ := ih
      refine ⟨exchange P i * g,H.mul_mem (ex i) hg,?_⟩
      change (exchange P i).val * g.val = _
      have e : (exchange P i).val = blocks (D i) := exchange_matrix i
      rw [Finset.sum_insert hi,e,eq]
      apply blocks_disjoint
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj =>
        single_mul_single_of_ne _ _ _ _ (show i ≠ j from fun h => hi (h.symm ▸ hj)) _
  have sum : (∑ j : I, D j) = 1 := by
    ext a b
    by_cases h : a = b
    · subst b; simp [D,Matrix.sum_apply,Matrix.single_apply]
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    rw [show D j = single j j (1:P) from rfl, Matrix.single_apply]
    split
    · grind
    · rfl
  obtain ⟨g,hg,eq⟩ := sub Finset.univ
  have w : swap I (1 : P) ∈ H := by
    suffices e : g = swap I (1 : P) from e ▸ hg
    apply Subtype.ext
    rw [eq,sum,swap_matrix one_ne_zero]
    simp [blocks]
  apply generate_shears up
  intro B sym
  have mem := H.mul_mem w (up _ (sym.smul ((1 : P)⁻¹ * -(1 : P)⁻¹)))
  rw [swap_shear one_ne_zero] at mem
  simpa using H.mul_mem mem (H.inv_mem w)

omit [Fintype I] in
theorem on_dense [TopologicalSpace P] {W : Type*} {f g : (I → P) → W}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    {t : P} (nt : t ≠ 0) (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (i : I) (agree : ∀ u, u i ≠ 0 → f u = g u) : f = g := by
  funext u
  by_cases h : u i = 0
  · let v := fun m : ℕ => Function.update u i (t^m)
    have tend : Tendsto v atTop (𝓝 u) := by
      apply tendsto_pi_nhds.mpr
      intro j
      by_cases e : j = i
      · subst j; simpa [v,h] using lim
      simpa [v,e] using (tendsto_const_nhds (x := u j) (f := atTop (α := ℕ)))
    obtain ⟨m,a,b⟩ := (tend.eventually (((IsLocallyConstant.iff_eventually_eq f).mp hf u).and
      ((IsLocallyConstant.iff_eventually_eq g).mp hg u))).exists
    exact a.symm.trans ((agree _ (by simpa [v] using pow_ne_zero m nt)).trans b)
  exact agree u h

variable {V W k : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

def agreement (ρ : GroupSp I P →* V ≃ₗ[k] V)
    (ν : GroupSp I P →* W ≃ₗ[k] W) (p : V →ₗ[k] W) :
    Subgroup (GroupSp I P) :=
    { carrier := {g | ∀ x, p (ρ g x) = ν g (p x)}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,ha,hb]
      inv_mem' := by
        intro a ha x
        apply (ν a).injective
        rw [← ha,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,
          ← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
        rfl }

theorem exchange_row {i j r : I} (h : i ≠ j) (ne : r ≠ j) (s : P) :
    Commute (exchange P j) (upper (testRow i r s) (row_symmetric _ _ _)) := by
  apply Subtype.ext
  let B := testRow i r s
  change (exchange P j).val * fromBlocks 1 B 0 1 = fromBlocks 1 B 0 1 * (exchange P j).val
  have z : (single j j 1 : Matrix I I P) * B = 0 := by
    unfold B testRow
    rw [Matrix.mul_add,single_mul_single_of_ne _ _ _ _ h.symm _,
      single_mul_single_of_ne _ _ _ _ ne.symm _,add_zero]
  have w : B * (single j j 1 : Matrix I I P) = 0 := by
    unfold B testRow
    rw [Matrix.add_mul,single_mul_single_of_ne _ _ _ _ ne _,
      single_mul_single_of_ne _ _ _ _ h _,add_zero]
  rw [exchange_matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp [Matrix.mul_sub,Matrix.sub_mul,z,w,add_comm]

theorem exchange_lower (j : I) :
    let D : Matrix I I P := single j j 1
    let sym : D.IsSymm := transpose_single _ _ _
    upper (-D) sym.neg * exchange P j = exchange P j * lower D sym := by
  intro D sym
  apply Subtype.ext
  change fromBlocks 1 (-D) 0 1 * (exchange P j).val =
    (exchange P j).val * fromBlocks 1 0 D 1
  rw [exchange_matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp [D,Matrix.mul_sub,Matrix.sub_mul,single_mul_single_same,add_comm]

variable {ρ : GroupSp I P →* V ≃ₗ[k] V}
    {ν : GroupSp I P →* W ≃ₗ[k] W} {p : V →ₗ[k] W}

def twist (ρ : GroupSp I P →* V ≃ₗ[k] V)
    (ν : GroupSp I P →* W ≃ₗ[k] W) (p : V →ₗ[k] W) (w : GroupSp I P) :=
  ((ν w).toLinearMap.comp p).comp (ρ w⁻¹).toLinearMap

theorem twist_mem {g h w : GroupSp I P} (e : w * g = h * w) :
    h ∈ agreement ρ ν (twist ρ ν p w) ↔ g ∈ agreement ρ ν p := by
  have eq (x : V) : twist ρ ν p w (ρ w x) = ν w (p x) := by
    change ν w (p (ρ w⁻¹ (ρ w x))) = _
    rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  have a (x : V) : ρ h (ρ w x) = ρ w (ρ g x) := by
    rw [← LinearEquiv.mul_apply,← map_mul,← e,map_mul,LinearEquiv.mul_apply]
  have b (y : W) : ν h (ν w y) = ν w (ν g y) := by
    rw [← LinearEquiv.mul_apply,← map_mul,← e,map_mul,LinearEquiv.mul_apply]
  constructor
  · intro mem x
    have h' := mem (ρ w x)
    rw [a,eq,eq,b] at h'
    exact (ν w).injective h'
  · intro mem x
    obtain ⟨v,rfl⟩ := (ρ w).surjective x
    rw [a,eq,eq,b,mem]

variable [TopologicalSpace P] {ψ : P → kˣ} {D : CharacterData ψ} {c : P}

/-- Only the formulas on the Siegel parabolic are required, in
addition to the existence of the full representation on W. -/
structure ScalarModel (ψ : P → kˣ) (c : P)
    (ν : GroupSp I P →* W ≃ₗ[k] W) where
  val : W →ₗ[k] (I → P) → k
  inj : Function.Injective val
  lc : ∀ y, IsLocallyConstant (val y)
  onto : ∀ F : (I → P) → k, IsLocallyConstant F → IsCompact (Function.support F) → F ∈ val.range
  shear : ∀ B : Matrix I I P, ∀ h : B.IsSymm, ∀ y u,
    val (ν (upper B h) y) u = (ψ (trace (point c u * B)) : k) * val y u
  changeVars : ∀ A : GL I P, ∀ y u, val (ν (levi A) y) u = val y (A.valᵀ *ᵥ u)

variable [NeZero (2 : P)] [IsAlgClosed k]

theorem ScalarModel.upper_of_rows (M : ScalarModel ψ c ν) (R : Spectrum D ρ) (nc : c ≠ 0)
    (i : I) (rows : ∀ j t, upper (testRow i j t) (row_symmetric _ _ _) ∈ agreement ρ ν p)
    (B : Matrix I I P) (h : B.IsSymm) : upper B h ∈ agreement ρ ν p := by
  intro x
  apply M.inj
  apply on_dense (M.lc _) (M.lc _) D.nz D.lim i
  intro u ni
  rw [M.shear]
  let l := (LinearMap.proj u).comp (M.val.comp p)
  apply row_functional D.add ρ D.nt R.per R.low nc ni l _ B h x
  intro j t y
  change M.val (p (ρ (upper _ _) y)) u = _ * M.val (p y) u
  rw [rows j t y,M.shear]

/-- At any nonzero rank-one parameter, a linear map into the scalar
model commuting with upper shears and Levi elements already commutes
with the whole symplectic group. -/
theorem ScalarModel.automatic [Nontrivial I] (M : ScalarModel ψ c ν) (R : Spectrum D ρ) (nc : c ≠ 0)
    (up : ∀ B : Matrix I I P, ∀ h : B.IsSymm, upper B h ∈ agreement ρ ν p)
    (lev : ∀ A : GL I P, levi A ∈ agreement ρ ν p) :
    ∀ g x, p (ρ g x) = ν g (p x) := by
  suffices full : agreement ρ ν p = ⊤ from fun g => show g ∈ agreement ρ ν p by rw [full]; trivial
  apply generate_exchanges up
  intro j
  obtain ⟨i,h⟩ := exists_ne j
  let w := exchange P j
  have rows (r : I) (s : P) :
      upper (testRow i r s) (row_symmetric _ _ _) ∈ agreement ρ ν (twist ρ ν p w) := by
    by_cases e : r = j
    · subst r
      exact (twist_mem (exchange_shift h s)).mpr (lev _)
    exact (twist_mem (exchange_row h e s).eq).mpr (up _ _)
  have lo := (twist_mem (ρ := ρ) (ν := ν) (p := p) (exchange_lower (P := P) j).symm).mp
    (M.upper_of_rows R nc i rows _ _)
  exact (agreement ρ ν p).mul_mem ((agreement ρ ν p).mul_mem (up _ _) lo) (up _ _)

end ACSP.Sp.PlaneTest

