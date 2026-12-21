import ACSP.PrincipalSeries
import ACSP.SphericalSurvival

/-! # Transferring diagonal relations from a spherical vector to every vector -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P k A X : Type} [Field P] [Field k] [Group A] [AddCommGroup X] [Module k X]
    {U : Subgroup A} {O : Subring P} {σ : A →* X ≃ₗ[k] X} {i : GL (Fin 2) P →* A}

local notation "τ" => σ.comp i
local notation "δ" => scaling P
variable (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (val : ∀ t : P, t ∈ O ∨ t⁻¹ ∈ O)
    (split : ∀ g : A, ∃ m : GL (Fin 2) P, ∃ a : A,
      g = i m * a ∧ ∀ h, Commute a (i h))
    {x : X} (nx : x ≠ 0) (fixed : ∀ g, integralGL O g → σ (i g) x = x)

include val split fixed in
theorem orbit_values (f : X →ₗ[k] k) (hf : invariant (τ) f) (g : A) :
    ∃ l : X →ₗ[k] k, invariant (τ) l ∧
      ∀ u, f (σ (i (δ u)) (σ g x)) = l (σ (i (δ u)) x) := by
  obtain ⟨m,a,rfl,comm⟩ := split g
  obtain ⟨b,c,e,hc,z,d₀,d₁⟩ := upper_decomposition val m
  let r := Units.mk0 _ d₀
  let s := Units.mk0 _ d₁
  let h := GeneralLinearGroup.scalar (Fin 2) s * δ (r/s)
  have eq : b = shear (b.val 0 1 / s.val) * h := triangular z rfl rfl
  have act (t : P) : i h * a * i (shear t) = i (shear ((r/s).val*t)) * (i h * a) := by
    rw [mul_assoc,(comm _).eq,← mul_assoc,← map_mul,← mul_assoc,← map_mul]
    have mov : h * shear t = shear ((r/s).val*t) * h := by
      unfold h
      rw [mul_assoc,show δ (r/s) = dilation (r/s) from rfl,dilate_shear,
        ← mul_assoc,(central_scalar s _).eq,mul_assoc]
    rw [mov]
  have H (u) : Commute (δ u) h :=
    (central_scalar s _).symm.mul_right ((Commute.all u (r/s)).map (δ))
  have unip (t : P) (y : X) : f (σ (i (shear t)) y) = f y := hf t y
  refine ⟨f.comp (σ (i h * a)).toLinearMap,?_,fun u => ?_⟩
  · intro t y
    change f (σ (i h * a) (σ (i (shear t)) y)) = _
    rw [← LinearEquiv.mul_apply,← map_mul,act,map_mul,LinearEquiv.mul_apply,unip]
    rfl
  rw [e,map_mul i b c,mul_assoc,← (comm c).eq,← mul_assoc,map_mul σ (_ * _) _,
    LinearEquiv.mul_apply,fixed _ hc,← LinearEquiv.mul_apply,← map_mul,← mul_assoc,
    ← map_mul i,eq,← mul_assoc (δ u)]
  change f (σ (i (dilation u * shear _ * h) * a) x) =
    f (σ (i h * a) (σ (i (δ u)) x))
  rw [dilate_shear,mul_assoc,show dilation u = δ u from rfl,(H u).eq,
    map_mul i (shear _),mul_assoc,map_mul σ (i (shear _)),LinearEquiv.mul_apply,unip,
    ← LinearEquiv.mul_apply,← map_mul,map_mul i h,mul_assoc,mul_assoc,(comm _).eq]

include irr val split nx fixed in
theorem transfer (R : (Pˣ → k) →ₗ[k] k)
    (test : ∀ l, invariant (τ) l → R (fun u => l (σ (i (δ u)) x)) = 0)
    (f : X →ₗ[k] k) (hf : invariant (τ) f) (y : X) :
    R (fun u => f (σ (i (δ u)) y)) = 0 := by
  let L : X →ₗ[k] Pˣ → k := LinearMap.pi (fun u => f.comp (σ (i (δ u))).toLinearMap)
  have le : Picard.cyclic σ x ≤ (R.comp L).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨l,hl,e⟩ := orbit_values val split fixed f hf g
    change R (fun u => f (σ (i (δ u)) (σ g x))) = 0
    simp_rw [e]
    exact test l hl
  exact le (show y ∈ Picard.cyclic σ x by rw [Picard.cyclic_full σ irr nx]; trivial)

end
end ACSP.ClassSet.Neighbor
