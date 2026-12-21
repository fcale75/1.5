import ACSP.ScalarCoordinates

/-!
# The essential submodule for the same scalar model

The formulas for upper shears and the Levi suffice for the separation,
central involution and changes of variables used in the proof of
irreducibility. The space X allows coordinates P × Z for the restriction
to the first symplectic plane.
-/
namespace ACSP.Sp
open Matrix Shear Slices
open scoped Matrix

variable {P k W X : Type*} [Field P] [Field k] [AddCommGroup W] [Module k W]

theorem point_pair {c : P} (nc : c ≠ 0) {u v : Col P}
    (eq : point c u = point c v) : u = v ∨ u = -v := by
  have mul (i j) : u i * u j = v i * v j := by
    apply mul_left_cancel₀ nc
    rw [← mul_assoc,← mul_assoc]
    exact congrArg (fun B : Mat P => B i j) eq
  have sq (i) : u i = v i ∨ u i = -v i :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using mul i i)
  by_cases z : u = 0
  · left
    ext i
    rcases sq i with e | e
    · exact e
    · simp [z] at e
      simp [z,e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp z
  change u i ≠ 0 at hi
  rcases sq i with e|e
  · left
    ext j
    exact mul_left_cancel₀ hi (by rw [mul,← e])
  · right
    ext j
    apply mul_left_cancel₀ hi
    rw [mul,Pi.neg_apply,e,neg_mul_neg]

variable [NeZero (2 : P)] {ψ : P → kˣ}

theorem separate_points (add : ∀ s t, ψ (s+t) = ψ s * ψ t) (nt : ∃ y, ψ y ≠ 1)
    {c : P} (nc : c ≠ 0) {u v : Col P} (ne : u ≠ v) (neg : u ≠ -v) :
    ∃ B : Mat P, B.IsSymm ∧ ψ (trace (point c u * B)) ≠ ψ (trace (point c v * B)) := by
  have sym (x : Col P) : (point c x).IsSymm := by
    ext i j
    simp only [point,transpose_apply,of_apply]
    ring
  by_contra! h
  suffices e : point c u = point c v from (point_pair nc e).elim ne neg
  ext i j
  apply mul_left_cancel₀ (NeZero.ne (2 : P))
  apply pair_separates add nt
  intro a
  rw [← row_trace (sym u),← row_trace (sym v)]
  exact h _ (row_symmetric i j a)

omit [NeZero (2 : P)] in
theorem all_changes (f : Col P ≃ₗ[P] Col P) :
    ∃ A : GL (Fin 3) P, ∀ x, A.valᵀ *ᵥ x = f x := by
  let B := LinearMap.toMatrix' f.toLinearMap
  have unit : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro a b e
    unfold B at e
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at e
    exact f.injective e)
  obtain ⟨A,ha⟩ := B.isUnit_transpose.mpr unit
  refine ⟨A,fun x => ?_⟩
  rw [ha,transpose_transpose]
  exact LinearMap.toMatrix'_mulVec _ _

omit [NeZero (2 : P)] in
theorem levi_neg (g : GroupSp (Fin 3) P) :
    g * levi (-1 : GL (Fin 3) P) = levi (-1 : GL (Fin 3) P) * g := by
  have e : (levi (-1 : GL (Fin 3) P)).val = -1 := by
    change fromBlocks (-1 : Mat P) 0 0 (-1 : Mat P)ᵀ = -1
    rw [transpose_neg,transpose_one]
    conv_rhs => rw [← fromBlocks_one (l := Fin 3) (m := Fin 3),Matrix.fromBlocks_neg]
    simp
  apply Subtype.ext
  change g.val * (levi (-1 : GL (Fin 3) P)).val = (levi (-1 : GL (Fin 3) P)).val * g.val
  rw [e,Matrix.mul_neg,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_one]

variable [TopologicalSpace P] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ν : GroupSp (Fin 3) P →* W ≃ₗ[k] W} {c : P}

theorem ScalarModel.distinguish (M : ScalarModel ψ c ν) :
    ∃ y x, M.val y (-x) ≠ M.val y x := by
  classical
  let x := first P
  have ne : x ≠ -x := by
    intro e
    have h : (2:P) • x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e
    exact first_ne ((smul_eq_zero.mp h).resolve_left (NeZero.ne _))
  obtain ⟨K,hK,intK,sub⟩ := exists_compact_subset (isOpen_compl_singleton (x := -x))
    (show x ∈ ({-x}ᶜ : Set (Col P)) from ne)
  obtain ⟨U,cl,mem,inside⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open intK isOpen_interior
  change IsClopen U at cl
  have cU := hK.of_isClosed_subset cl.1 (inside.trans interior_subset)
  have out : -x ∉ U := fun hx => sub (interior_subset (inside hx)) rfl
  let h := (LocallyConstant.const _ (1 : k)).indicator cl
  have off (z) (hz : z ∉ U) : h z = 0 := LocallyConstant.indicator_of_notMem _ _ hz
  have on : h x = 1 := LocallyConstant.indicator_of_mem _ _ mem
  have cp : IsCompact (Function.support h) := cU.of_isClosed_subset
    (h.isLocallyConstant.isOpen_fiber 0).isClosed_compl
    (fun z hz => by_contra fun hn => hz (off z hn))
  obtain ⟨y,hy⟩ := M.onto h h.isLocallyConstant cp
  exact ⟨y,x,by rw [hy,off _ out,on]; exact zero_ne_one⟩

variable [AddCommGroup X] [Module P X] [TopologicalSpace X] [IsTopologicalRing P]

def ScalarModel.model (M : ScalarModel ψ c ν) (D : CharacterData ψ)
    (nc : c ≠ 0) (cp : ∀ y, IsCompact (Function.support (M.val y)))
    (e : X ≃ₗ[P] Col P) (ec : Continuous e) (ei : Continuous e.symm) : Weil.Model P X ν where
  val := LinearMap.pi (fun x => (LinearMap.proj (e x)).comp M.val)
  inj := by
    intro y z h
    apply M.inj
    funext v
    obtain ⟨x,rfl⟩ := e.surjective v
    exact congrFun h x
  lc y := (M.lc y).comp_continuous ec
  cp y := by
    have h : IsCompact (e.toEquiv ⁻¹' Function.support (M.val y)) := by
      rw [← e.toEquiv.image_symm_eq_preimage]
      exact (cp y).image ei
    exact h
  levi a := by
    let f := (e.symm.trans a).trans e
    obtain ⟨A,hA⟩ := all_changes f
    refine ⟨levi A,fun y => ?_⟩
    funext x
    change M.val (ν (levi A) y) (e x) = M.val y (e (a x))
    rw [M.changeVars,hA]
    simp [f]
  shear x y ne neg := by
    obtain ⟨B,hB,h⟩ := separate_points D.add D.nt nc (e.injective.ne ne)
      (show e x ≠ -e y by rw [← map_neg]; exact e.injective.ne neg)
    let m := fun u => (ψ (trace (point c (e u) * B)) : k)
    have cont : Continuous (fun u => trace (point c (e u) * B)) := by
      unfold point
      fun_prop (disch := assumption)
    refine ⟨upper B hB,m,(D.lc.comp_continuous cont).comp Units.val,
      fun z => h (Units.ext z),?_⟩
    exact fun z => funext (fun u => M.shear B hB z (e u))
  J := levi (-1)
  central := levi_neg
  reflect y x := by
    change M.val (ν (levi (-1)) y) (e x) = M.val y (e (-x))
    rw [M.changeVars]
    change M.val y ((-1 : Mat P)ᵀ *ᵥ e x) = _
    rw [transpose_neg,transpose_one,neg_mulVec,one_mulVec,map_neg]
  asymmetric := by
    obtain ⟨y,u,h⟩ := M.distinguish
    obtain ⟨x,rfl⟩ := e.surjective u
    exact ⟨y,x,show M.val y (e (-x)) ≠ M.val y (e x) by rwa [map_neg]⟩

end ACSP.Sp
