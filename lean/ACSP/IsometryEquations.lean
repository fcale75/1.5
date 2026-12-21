import ACSP.GeometricTypeC

/-! # Equations for a quaternionic isometry and its inverse on the given basis -/
namespace ACSP.Hermitian.ScalarPoints.Equations
noncomputable section
variable {D E I : Type} [Ring D] [StarRing D] [Ring E] [StarRing E]
    [Fintype I] (H : Form D (I → D))

def lin (x : I → I → D) : (I → D) →ₗ[D] (I → D) :=
  (Pi.basisFun D I).constr ℤ x

omit [StarRing D] in
theorem axis (x : I → I → D) (i : I) : lin x (Pi.basisFun D I i) = x i :=
  (Pi.basisFun D I).constr_basis _ _ i

omit [StarRing D] in
theorem value (x : I → I → D) (v : I → D) (j : I) :
    lin x v j = ∑ i, v i * x i j := by
  conv => lhs; rw [← basis_expand v]
  simp only [map_sum,map_smul,axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def relation (x : Bool → I → I → D) : Option Bool → I → I → D
  | none, i, j => H.h (x false i) (x false j) - H.h (Pi.basisFun D I i) (Pi.basisFun D I j)
  | some c, i, j => lin (x c) (x (!c) i) j - Pi.basisFun D I i j

def columns (g : H.group) (c : Bool) (i : I) : I → D :=
  (if c then g⁻¹ else g).val (Pi.basisFun D I i)

theorem recover (g : H.group) (c : Bool) :
    lin (columns H g c) = (if c then g⁻¹ else g).val.toLinearMap := by
  apply (Pi.basisFun D I).ext
  intro i
  rw [axis]
  rfl

theorem injective : Function.Injective (columns H) := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun D I).ext
  intro i
  exact congrFun (congrFun e false) i

theorem zero (g : H.group) (c : Option Bool) (i j : I) :
    relation H (columns H g) c i j = 0 := by
  cases c with
  | none => exact sub_eq_zero.mpr (g.property _ _)
  | some c =>
    rw [relation,sub_eq_zero,recover]
    cases c
    · exact congrFun (g.val.apply_symm_apply (Pi.basisFun D I i)) j
    · exact congrFun (g.val.symm_apply_apply (Pi.basisFun D I i)) j

theorem realize (x : Bool → I → I → D) (h : ∀ c i j, relation H x c i j = 0) :
    ∃ g : H.group, columns H g = x := by
  have inv (c : Bool) : (lin (x c)).comp (lin (x (!c))) = LinearMap.id := by
    apply (Pi.basisFun D I).ext
    intro i
    rw [LinearMap.comp_apply,axis]
    exact funext fun j => sub_eq_zero.mp (h (some c) i j)
  let g : (I → D) ≃ₗ[D] (I → D) := LinearEquiv.ofLinearMap (lin (x false)) (lin (x true)) (inv false) (inv true)
  have preserves : H.Preserves g := by
    apply (H.preserves_iff (Pi.basisFun D I) g).mpr
    intro i j
    change H.h (lin (x false) _) (lin (x false) _) = _
    rw [axis,axis]
    exact sub_eq_zero.mp (h none i j)
  refine ⟨⟨g,preserves⟩,?_⟩
  funext c i
  cases c
  · exact axis (x false) i
  · exact axis (x true) i

variable [DecidableEq I] {L : Form E (I → E)} (f : D →+* E)
    (compat : ∀ x y, L.h (f ∘ x) (f ∘ y) = f (H.h x y))

include compat in
theorem natural (x : Bool → I → I → D) (c : Option Bool) (i j : I) :
    relation L (fun u k => f ∘ x u k) c i j = f (relation H x c i j) := by
  cases c with
  | none =>
    simp only [relation,compat,map_sub]
    rw [← compat (Pi.basisFun D I i) (Pi.basisFun D I j), basis_map, basis_map]
  | some c =>
    simp only [relation,value,Function.comp_apply,map_sub,map_sum,map_mul]
    rw [show f (Pi.basisFun D I i j) = Pi.basisFun E I i j from congrFun (basis_map f i) j]

theorem extend (g : H.group) (c : Bool) (i : I) :
    columns L (extendGroup f compat g) c i = f ∘ columns H g c i := by
  unfold columns
  rw [← basis_map f i]
  cases c
  · exact extendGroup_point f compat g _
  · simp only [↓reduceIte,← map_inv]
    exact extendGroup_point f compat g⁻¹ _

end
end ACSP.Hermitian.ScalarPoints.Equations
