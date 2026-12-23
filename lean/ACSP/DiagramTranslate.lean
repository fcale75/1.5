import ACSP.DiagramWeightSum

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

def normalize (o : ι) (a : ι → ℤ) : ι → ℤ := a - (∑ i, a i) • basis o

theorem normalized (o : ι) {a : ι → ℤ} (h : ∑ i, a i = 0) : normalize o a = a := by
  simp [normalize,h]

theorem normalize_sum (o : ι) (a : ι → ℤ) : ∑ i, normalize o a i = 0 := by
  simp only [normalize,Pi.sub_apply,Finset.sum_sub_distrib,Pi.smul_apply,
    ← Finset.mul_sum,basis_sum,smul_eq_mul,mul_one,sub_self]

def translate (o : ι) (a : ι → ℤ) (l : G × Weight ι r) : G × Weight ι r :=
  (l.1,⟨normalize o a + l.2.val,by
    simp only [Pi.add_apply,Finset.sum_add_distrib,normalize_sum,l.2.property,zero_add]⟩)

theorem plus (o : ι) (a b : ι → ℤ) (l : G × Weight ι r) :
    translate o (a+b) l = translate o a (translate o b l) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change normalize o (a+b) + l.2.val = normalize o a + (normalize o b + l.2.val)
  unfold normalize
  simp only [Pi.add_apply,Finset.sum_add_distrib,add_smul]
  abel

def action (k G : Type) [Field k] (r : ℕ) (o : ι) : Action ι k ((G × Weight ι r) →₀ k) where
  move a := Finsupp.lmapDomain k k (translate o a)
  zero := by
    have h : (translate o 0 : G × Weight ι r → _) = id := by
      funext l
      refine Prod.ext rfl ?_
      exact Subtype.ext (by simp [translate,normalize])
    rw [h,Finsupp.lmapDomain_id]; rfl
  add a b := by
    have h : (translate o (a+b) : G × Weight ι r → _) = translate o a ∘ translate o b :=
      funext (plus o a b)
    rw [h,Finsupp.lmapDomain_comp]; rfl

theorem on_single (o : ι) (a : ι → ℤ) (l : G × Weight ι r) (c : k) :
    (action k G r o).move a (Finsupp.single l c) = Finsupp.single (translate o a l) c :=
  Finsupp.mapDomain_single

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness
