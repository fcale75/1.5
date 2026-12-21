import ACSP.SliceAction

/-!
# Constructing maps to a two-variable Schrödinger model

Fix one frequency functional at u on the slice uᵢ = d. Its translates
give scalar functions on the slice. The translation matrices compose
exactly, so this construction does not require the stabilizer assertion
or any choice of basis in a multiplicity space.
-/
namespace ACSP.Sp
open Matrix Shear Frequency Slices Intertwining
open scoped Matrix

variable {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    {i : Fin 3} {d c : P}

def delta (u v : Slice i d) : Mat P :=
  vecMulVec (Pi.single i (1 : P)) (d⁻¹ • (v.val - u.val))

theorem translate_mul (u v w : Slice i d) :
    (1 + delta u v) * (1 + delta v w) = 1 + delta u w := by
  have z : delta u v * delta v w = 0 := by
    unfold delta
    rw [vecMulVec_mul_vecMulVec,dotProduct_single]
    simp [u.property,v.property]
  have h : delta u v + delta v w = delta u w := by
    unfold delta
    rw [← vecMulVec_add,← smul_add]
    congr 2
    abel
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,z,add_zero,← h]
  abel

def slide (u v : Slice i d) : GL (Fin 3) P :=
  ⟨1 + delta u v,1 + delta v u,by rw [translate_mul]; simp [delta],
    by rw [translate_mul]; simp [delta]⟩

theorem slide_mul (u v w : Slice i d) : slide u v * slide v w = slide u w :=
  Units.ext (translate_mul _ _ _)

@[simp] theorem slide_self (u : Slice i d) : slide u u = 1 := by
  apply Units.ext
  change 1 + delta u u = 1
  simp [delta]

theorem slide_col (nd : d ≠ 0) (u v : Slice i d) :
    (slide u v).valᵀ *ᵥ u.val = v.val := by
  change (1 + delta u v)ᵀ *ᵥ u.val = v.val
  rw [transpose_add,transpose_one,add_mulVec,one_mulVec,delta,transpose_vecMulVec,outer,
    single_dotProduct,u.property,one_mul,smul_inv_smul₀ nd,add_sub_cancel]

variable {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (l : V →ₗ[k] k)

def Functional (c : P) (u : Col P) : Prop :=
  ∀ a : N (Fin 3) P, ∀ x, l (ρ a.val x) = (traceChar add (point c u) a : k) * l x

def onSlice (u : Slice i d) : V →ₗ[k] Slice i d → k where
  toFun x v := l (ρ (levi (slide u v)) x)
  map_add' := by intro a b; ext; simp
  map_smul' := by intro a b; ext; simp

theorem at_start (u : Slice i d) (x : V) : onSlice ρ l u x u = l x := by
  change l (ρ (levi (slide u u)) x) = l x
  simp

theorem onSlice_translate (u v w : Slice i d) (x : V) :
    onSlice ρ l u (ρ (levi (slide v w)) x) v = onSlice ρ l u x w := by
  change l (ρ (levi (slide u v)) (ρ (levi (slide v w)) x)) = _
  rw [← LinearEquiv.mul_apply,← map_mul,← map_mul,slide_mul]
  rfl

theorem onSlice_shear (nd : d ≠ 0) {u : Slice i d} (hl : Functional add ρ l c u.val)
    (v : Slice i d) (B : Mat P) (sym : B.IsSymm) (x : V) :
    onSlice ρ l u (ρ (upper B sym) x) v =
      (ψ (trace (point c v.val * B)) : k) * onSlice ρ l u x v := by
  let A := slide u v
  change l (ρ (levi A) (ρ (upper B sym) x)) = _ * l (ρ (levi A) x)
  rw [← LinearEquiv.mul_apply,← map_mul,levi_shear,map_mul,LinearEquiv.mul_apply]
  have eq := hl (n _ (conjugate_param A B sym)) (ρ (levi A) x)
  change l _ = (ψ (trace (point c u.val * (A.val * B * A.valᵀ))) : k) * _ at eq
  rw [trace_change,point_change,show A.valᵀ *ᵥ u.val = v.val from slide_col nd u v] at eq
  exact eq

theorem onSlice_detects (nd : d ≠ 0) {u : Slice i d} (hl : Functional add ρ l c u.val)
    (v : Slice i d) {x : V} (nz : onSlice ρ l u x v ≠ 0) :
    freq add ρ (point c v.val) x := by
  refine (functional _ _ _).mpr ⟨(LinearMap.proj v).comp (onSlice ρ l u),nz,?_⟩
  intro a y
  obtain ⟨B,h,rfl⟩ := param a
  exact onSlice_shear add ρ l nd hl v B h y

variable [TopologicalSpace P] [IsTopologicalRing P]

theorem onSlice_lc (u : Slice i d) (x : V) (smooth : IsLocallyConstant (fun g => ρ g x)) :
    IsLocallyConstant (onSlice ρ l u x) := by
  have cont : Continuous (fun v => levi (slide u v)) := by
    apply Continuous.subtype_mk
    change Continuous (fun v => fromBlocks (1 + delta u v) 0 0 (1 + delta v u)ᵀ)
    unfold delta
    fun_prop
  exact (smooth.comp_continuous cont).comp l

theorem onSlice_compact [T1Space P] (O : Subring P) [CompactSpace O]
    (valuation : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Filter.Tendsto (fun m : ℕ => t^m) Filter.atTop (nhds 0))
    (nd : d ≠ 0) (nc : c ≠ 0) {u : Slice i d} (hl : Functional add ρ l c u.val)
    (x : V) (smooth : IsLocallyConstant (fun g => ρ g x)) :
    IsCompact (Function.support (onSlice ρ l u x)) := by
  obtain ⟨K,cp,_,bound⟩ := support add ρ c O valuation conductor ht lim x smooth nc
  have closed : IsClosed {v : Col P | v i = d} :=
    isClosed_singleton.preimage (continuous_apply i)
  have compact := closed.isClosedEmbedding_subtypeVal.isCompact_preimage cp
  apply compact.of_isClosed_subset ((onSlice_lc ρ l u x smooth).isOpen_fiber 0).isClosed_compl
  intro v nz
  have ne : v.val ≠ 0 := fun z => nd (v.property.symm.trans (congrFun z i))
  exact bound _ ne ((atPoint_ne add ρ c _ ne x).mpr (onSlice_detects add ρ l nd hl v nz))

variable {Y Q : Type*} [AddCommGroup Y] [Module k Y]

/-- A linear family of Schwartz functions can be read in any concrete
realization of the Schwartz space. -/
theorem lift_schwartz {T : Type*} [TopologicalSpace T]
    (val : Y →ₗ[k] T → k) (inj : Function.Injective val)
    (onto : ∀ F : T → k, IsLocallyConstant F → IsCompact (Function.support F) → F ∈ val.range)
    (F : V →ₗ[k] T → k) (lc : ∀ x, IsLocallyConstant (F x))
    (cp : ∀ x, IsCompact (Function.support (F x))) :
    ∃ f : V →ₗ[k] Y, ∀ x, val (f x) = F x := by
  let g := F.codRestrict val.range (fun x => onto _ (lc x) (cp x))
  let e := LinearEquiv.ofInjective val inj
  exact ⟨e.symm.toLinearMap.comp g,fun x => congrArg Subtype.val (e.apply_symm_apply (g x))⟩

omit [TopologicalSpace P] [IsTopologicalRing P] in
theorem onSlice_respects (nd : d ≠ 0) {u : Slice i d} (hl : Functional add ρ l c u.val)
    (val : Y →ₗ[k] Slice i d → k) (inj : Function.Injective val)
    (a : Q → GroupSp (Fin 3) P) (b : Q → Y ≃ₗ[k] Y)
    (ops : ∀ q v, ∃ w : Slice i d, ∃ B : Mat P, ∃ h : B.IsSymm,
      a q = upper B h * levi (slide v w) ∧
      ∀ y, val (b q y) v = (ψ (trace (point c v.val * B)) : k) * val y w)
    (f : V →ₗ[k] Y) (eq : ∀ x, val (f x) = onSlice ρ l u x) :
    Respects (fun q => ρ (a q)) b f := by
  intro q x
  apply inj
  funext v
  obtain ⟨w,B,h,act,formula⟩ := ops q v
  change val (f (ρ (a q) x)) v = _
  rw [formula,eq,eq,act,map_mul,LinearEquiv.mul_apply,onSlice_shear add ρ l nd hl,
    onSlice_translate]

end ACSP.Sp
