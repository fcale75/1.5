import ACSP.AdelicScalar
/-! # Linear and bilinear operations on adelic coordinates -/
namespace ACSP.Arithmetic.Adelic
open NumberField IsDedekindDomain Module Topology
open scoped NumberField.AdeleRing
noncomputable section
variable {F R : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {δ : R → L.H}
variable {V W X : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup X] [Module F X]

def Extends {L : LocalGroups (HeightOneSpectrum (𝓞 F))} (δ : R → L.H) (f : R → V) : Prop :=
  ∀ l : V →ₗ[F] F, Scalar δ (fun x => l (f x))

namespace Extends
variable {f g : R → V} {h : R → W}

theorem const (δ : R → L.H) (x : V) : Extends δ (fun _ => x) := fun l => Scalar.const δ (l x)

theorem add (a : Extends δ f) (b : Extends δ g) : Extends δ (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact (a l).add (b l)

theorem linear (a : Extends δ f) (u : V →ₗ[F] W) :
    Extends δ (fun x => u (f x)) := fun l => a (l.comp u)

theorem pair (a : Extends δ f) (b : Extends δ h) :
    Extends δ (fun x => (f x,h x)) := by
  have e : (fun x => (f x,h x)) =
      fun x => LinearMap.inl F V W (f x) + LinearMap.inr F V W (h x) := by
    funext x
    simp
  rw [e]
  exact (a.linear _).add (b.linear _)

theorem sum {I : Type} (s : Finset I) {f : I → R → V} (a : ∀ i, Extends δ (f i)) :
    Extends δ (fun x => ∑ i ∈ s, f i x) := by
  intro l
  simp only [map_sum]
  exact Scalar.sum s (f := fun i x => l (f i x)) (fun i => a i l)

theorem smul {s : R → F} (a : Scalar δ s) (b : Extends δ f) :
    Extends δ (fun x => s x • f x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact a.mul (b l)

theorem basis {I : Type} [Fintype I] (b : Basis I F V)
    (a : ∀ i, Scalar δ (fun x => b.repr (f x) i)) : Extends δ f := by
  have e : f = fun x => ∑ i, b.repr (f x) i • b i := funext fun x => (b.sum_repr _).symm
  rw [e]
  exact sum _ (f := fun i x => b.repr (f x) i • b i)
    (fun i => smul (a i) (const δ (b i)))

theorem bilin [FiniteDimensional F V] (a : Extends δ f) (b : Extends δ h)
    (u : V →ₗ[F] W →ₗ[F] X) : Extends δ (fun x => u (f x) (h x)) := by
  let e := finBasis F V
  have eq (x : R) : u (f x) (h x) = ∑ i, e.repr (f x) i • u (e i) (h x) := by
    conv_lhs => rw [← e.sum_repr (f x)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [eq]
  exact sum _ (f := fun i x => e.repr (f x) i • u (e i) (h x))
    (fun i => smul (a (e.coord i)) (b.linear _))

theorem functions {I : Type} [Fintype I] {f : R → I → V}
    (h : ∀ i, Extends δ (fun x => f x i)) : Extends δ f := by
  classical
  have e : f = fun x => ∑ i, Pi.single i (f x i) := funext fun x => (Finset.univ_sum_single _).symm
  rw [e]
  exact sum _ (f := fun i x => Pi.single i (f x i))
    (fun i => (h i).linear (LinearMap.single F (fun _ => V) i))

theorem matrices {I J : Type} [Fintype I] [Fintype J] {f : R → Matrix I J V}
    (h : ∀ i j, Extends δ (fun x => f x i j)) : Extends δ f := by
  have e : Extends δ (fun x i j => f x i j) :=
    functions (fun i => functions (fun j => h i j))
  exact e.linear (Matrix.ofLinearEquiv (R := F)).toLinearMap

theorem mul {D : Type} [Ring D] [Algebra F D] [FiniteDimensional F D]
    {f g : R → D} (a : Extends δ f) (b : Extends δ g) : Extends δ (fun x => f x * g x) :=
  a.bilin b (LinearMap.mul F D)

end Extends
end
end ACSP.Arithmetic.Adelic
