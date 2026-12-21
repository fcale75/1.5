import ACSP.TopModuleBoundaries

/-! # The converse via the actual quotient by the image, with its quotient topology -/
namespace ACSP.Wild
open CategoryTheory CategoryTheory.Limits
variable {k : Type} [Field k] [TopologicalSpace k]

theorem boundaries_of_zero (K : CochainComplex (TopModuleCat.{0} k) ℕ) (i n : ℕ)
    (prev : (ComplexShape.up ℕ).prev n = i) (h : IsZero (K.homology n))
    (x : K.X n) (cl : (K.d n (n+1)).hom x = 0) :
    ∃ y : K.X i, (K.d i n).hom y = x := by
  obtain ⟨a,ha⟩ := KernelFork.IsLimit.lift' (K.cyclesIsKernel n (n+1) (by simp))
    (TopModuleCat.kerι _) (TopModuleCat.kerι_comp _)
  let z : TopModuleCat.ker (K.d n (n+1)) := ⟨x,cl⟩
  have ax : (K.iCycles n).hom (a.hom z) = x := ConcreteCategory.congr_hom ha z
  obtain ⟨b,hb⟩ := CokernelCofork.IsColimit.desc' (K.homologyIsCokernel i n prev)
    (TopModuleCat.cokerπ _) (TopModuleCat.comp_cokerπ _)
  have e : TopModuleCat.cokerπ (K.toCycles i n) = 0 :=
    hb.symm.trans (by rw [h.eq_of_src b 0,comp_zero])
  have mem : a.hom z ∈ (K.toCycles i n).hom.range :=
    (Submodule.Quotient.mk_eq_zero _).mp (ConcreteCategory.congr_hom e (a.hom z))
  obtain ⟨y,hy⟩ := mem
  refine ⟨y,?_⟩
  have eq : (K.iCycles n).hom ((K.toCycles i n).hom y) = (K.d i n).hom y :=
    ConcreteCategory.congr_hom (K.toCycles_i i n) y
  exact eq.symm.trans ((congrArg (K.iCycles n).hom hy).trans ax)

end ACSP.Wild
