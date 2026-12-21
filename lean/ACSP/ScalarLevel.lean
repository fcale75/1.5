import ACSP.SquareFrob
import ACSP.ClassLevels

/-!
# Trivial central character on the definite class set

Adjoin all scalar ideles to the open level V. A rational norm
at this larger level has even valuations, and is locally square
at the tests. The global square root supplies the rational scalar
required for descent.
-/
namespace ACSP.ClassSet
open NumberField IsDedekindDomain TwoLines
noncomputable section

variable {K A T N : Type} [Field K] [NumberField K] [Group A] [Group T] [CommGroup N]
    {ν : A →* N} {Γ V : Subgroup A} {Δ : Subgroup T} {e : T →* A}
    {δ : Kˣ →* N} {s : N →* A}
    {M : HeightOneSpectrum (𝓞 K) → Type} [∀ q, CommGroup (M q)]
    {π : ∀ q, N →* M q} {B : Set (HeightOneSpectrum (𝓞 K))}

structure Scalars (ν : A →* N) (Γ : Subgroup A) (δ : Kˣ →* N) (s : N →* A) : Prop where
  central : s.range ≤ Subgroup.center A
  square : ∀ x, ν (s x) = x^2
  rational : ∀ a ∈ Γ, ∃ b, δ b = ν a
  scalar : ∀ b, s (δ b) ∈ Γ

def withScalars (s : N →* A) (V : Subgroup A) := s.range ⊔ V

omit [NumberField K] in
theorem Scalars.mem (H : Scalars ν Γ δ s) (a : A) :
    a ∈ withScalars s V ↔ ∃ x, ∃ v ∈ V, s x * v = a := by
  let _ := Subgroup.normal_of_le_center H.central
  rw [withScalars,Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,v,hv,rfl⟩
    exact ⟨x,v,hv,rfl⟩
  rintro ⟨x,v,hv,rfl⟩
  exact ⟨_,⟨x,rfl⟩,v,hv,rfl⟩

structure IntegralNorm (ν : A →* N) (V : Subgroup A) (δ : Kˣ →* N)
    (π : ∀ q, N →* M q) (B : Set (HeightOneSpectrum (𝓞 K))) where
  val : HeightOneSpectrum (𝓞 K) → N →* Multiplicative ℤ
  agrees : ∀ q a, val q (δ a) = q.valuationOfNeZero a
  units : ∀ v ∈ V, ∀ q, val q (ν v) = 1
  tests : SquareTests (fun q => (π q).comp δ) B
  small : ∀ v ∈ V, ∀ q ∈ B, IsSquare (π q (ν v))

theorem IntegralNorm.square (H : IntegralNorm ν V δ π B) (Z : Scalars ν Γ δ s)
    {a : Kˣ} {u : A} (hu : u ∈ withScalars s V) (eq : δ a = ν u) : IsSquare a := by
  obtain ⟨x,v,hv,rfl⟩ := (Z.mem u).mp hu
  rw [map_mul,Z.square] at eq
  apply H.tests
  · intro q _
    rw [← H.agrees,eq,map_mul,H.units _ hv,mul_one,map_pow,pow_two]
    exact ⟨(H.val q x).toAdd,rfl⟩
  intro q hq
  rw [MonoidHom.comp_apply,eq,map_mul,map_pow]
  exact (IsSquare.sq _).mul (H.small _ hv q hq)

variable [TopologicalSpace A] [TopologicalSpace T]

theorem IntegralNorm.level (H : IntegralNorm ν V δ π B) (Z : Scalars ν Γ δ s)
    (C : NormKernel ν Γ Δ e) :
    Level e ν Γ (withScalars s V) (withScalars s V) Δ ((withScalars s V).comap e) := by
  refine ⟨C.emb.injective,?_,?_,?_,le_rfl,?_⟩
  · intro t
    exact MonoidHom.mem_ker.mp (C.kernel ▸ (show e t ∈ e.range from ⟨t,rfl⟩))
  · intro a ha norm
    obtain ⟨t,rfl⟩ := (show a ∈ e.range by rw [C.kernel]; exact norm)
    exact ⟨t,by rw [← C.points]; exact ha,rfl⟩
  · intro u hu norm
    obtain ⟨t,rfl⟩ := (show u ∈ e.range by rw [C.kernel]; exact norm)
    exact ⟨t,hu,rfl⟩
  intro a ha u hu norm
  obtain ⟨b,hb⟩ := Z.rational _ ha
  have eq : δ b = ν u⁻¹ := by rw [hb,map_inv,eq_inv_of_mul_eq_one_left norm]
  obtain ⟨c,hc⟩ := (isSquare_iff_exists_sq _).mp
    (H.square Z ((withScalars s V).inv_mem hu) eq)
  have mem : s (δ c) ∈ s.range := ⟨_,rfl⟩
  exact ⟨_,Z.central mem,Z.scalar c,(show s.range ≤ withScalars s V from le_sup_left) mem,by rw [Z.square,← hb,hc,map_pow]⟩

end
end ACSP.ClassSet
