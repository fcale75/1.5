import ACSP.HurwitzReadEntries

/-!
# The two copies of the quaternion units

Use one of twelve units up to sign for the common factor, and an
independent signed unit for the middle factor. We only need that
these expressions are distinct, since the upper bound is proved
inside the abstract presentation.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion
open ACSP.Hurwitz.Words.Thirteen

def Realizes (l m : Q) : Prop :=
  ∃ y : Linear, mat y = D l m ∧ ∃ g ∈ Subgroup.closure rotationsSet, cusp g = project y

theorem Realizes.mul {l m u v : Q} (a : Realizes l m) (b : Realizes u v) :
    Realizes (l*u) (m*v) := by
  obtain ⟨x,hx,g,hg,eg⟩ := a
  obtain ⟨y,hy,k,hk,ek⟩ := b
  refine ⟨x*y,by rw [mat_mul,hx,hy,D_mul],g*k,Subgroup.mul_mem _ hg hk,?_⟩
  rw [map_mul,map_mul,eg,ek]

theorem Realizes.conj {l m : Q} (a : Realizes l m) : Realizes (star l) (star m) := by
  obtain ⟨x,hx,g,hg,eg⟩ := a
  exact ⟨x⁻¹,by rw [mat_inv,hx,D_adj],g⁻¹,Subgroup.inv_mem _ hg,by rw [map_inv,map_inv,eg]⟩

def Both (l : Q) := Realizes 1 l ∧ Realizes l l

theorem Both.mul {l m : Q} (a : Both l) (b : Both m) : Both (l*m) :=
  ⟨by simpa only [mul_one] using a.1.mul b.1,a.2.mul b.2⟩

theorem Both.conj {l : Q} (a : Both l) : Both (star l) :=
  ⟨by simpa only [star_one] using a.1.conj,a.2.conj⟩

theorem both_one : Both 1 := by
  have e : Realizes 1 1 := ⟨1,D_one.symm,1,Subgroup.one_mem _,by rw [map_one,map_one]⟩
  exact ⟨e,e⟩

theorem both_i : Both i := by
  constructor
  · refine ⟨lifts.i,rfl,vertex.i,Subgroup.subset_closure (by simp [rotationsSet,R]),?_⟩
    exact generators.cusp_gen relations_hold 0
  · refine ⟨lifts.u,rfl,vertex.u,Subgroup.subset_closure (by simp [rotationsSet,C]),?_⟩
    exact generators.cusp_gen relations_hold 2

theorem both_sigma : Both σ := by
  constructor
  · refine ⟨lifts.r,rfl,vertex.r,Subgroup.subset_closure (by simp [rotationsSet,R]),?_⟩
    exact generators.cusp_gen relations_hold 1
  · refine ⟨lifts.c,rfl,vertex.c,Subgroup.subset_closure (by simp [rotationsSet,C]),?_⟩
    exact generators.cusp_gen relations_hold 3

theorem both_j : Both j := by
  rw [← show σ * i * star σ = j by decide +kernel]
  exact (both_sigma.mul both_i).mul both_sigma.conj

theorem both_k : Both k := by
  rw [← show i * j = k by decide +kernel]
  exact both_i.mul both_j

theorem Both.neg {l : Q} (a : Both l) : Both (-l) := by
  have e := (both_i.mul both_i).mul a
  rwa [show i*i = -1 by decide +kernel,neg_one_mul] at e

def rep : Fin 12 → Q :=
  ![1,i,j,k,σ,i*σ,j*σ,k*σ,star σ,i*star σ,j*star σ,k*star σ]

theorem rep_both (x : Fin 12) : Both (rep x) := by
  fin_cases x
  · exact both_one
  · exact both_i
  · exact both_j
  · exact both_k
  · exact both_sigma
  · exact both_i.mul both_sigma
  · exact both_j.mul both_sigma
  · exact both_k.mul both_sigma
  · exact both_sigma.conj
  · exact both_i.mul both_sigma.conj
  · exact both_j.mul both_sigma.conj
  · exact both_k.mul both_sigma.conj

theorem rep_units : ∀ x, rep x * star (rep x) = 1 := by decide +kernel
theorem rep_distinct : ∀ x y, rep x = rep y → x = y := by decide +kernel
theorem rep_sign : ∀ x y, rep x ≠ -rep y := by decide +kernel

def signed (x : Bool × Fin 12) : Q := if x.1 then -(rep x.2) else rep x.2

theorem signed_both (x : Bool × Fin 12) : Both (signed x) := by
  unfold signed
  split
  · exact (rep_both _).neg
  exact rep_both _

theorem signed_distinct : Function.Injective signed := by
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  cases a <;> cases b <;> simp only [signed,ite_true,Bool.false_eq_true,ite_false,neg_inj] at e
  · rw [rep_distinct _ _ e]
  · exact (rep_sign x y e).elim
  · exact (rep_sign y x e.symm).elim
  · rw [rep_distinct _ _ e]

end
end ACSP.Hurwitz.Arithmetic
