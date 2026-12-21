import ACSP.HurwitzModule

/-! # The extra quotient at levels three and five

These results concern the possible extensions as finite group modules.
Occurrence in the cohomology of the lattice is a separate question.
-/
namespace ACSP.Hurwitz
open Sp Sp.Parameter Module
noncomputable section
variable {F k : Type} [Field F] [Field k] [CharP k 2]

theorem dimensions (F k : Type) [Field F] [Fintype F] [DecidableEq F] [Field k] [CharP k 2]
    (two : (2 : F) ≠ 0) :
    2 * finrank k (S F k) + 1 = Fintype.card F ^ 3 ∧
    finrank k (Extra F k) = finrank k (S F k) + 2 := by
  let n := symmetrize F k
  let m : Functions F k →ₗ[k] S F k := n.codRestrict _ (by
    intro f
    rw [← range_S two]
    exact n.mem_range_self _)
  let p := m.prod (LinearMap.proj (0 : Space F) : Functions F k →ₗ[k] k)
  have onto : Function.Surjective p := by
    rintro ⟨⟨f,hf⟩,c⟩
    rw [← range_S two] at hf
    obtain ⟨u,rfl⟩ := hf
    refine ⟨u + (c-u 0) • delta F k,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change symmetrize F k (u + (c-u 0) • delta F k) = symmetrize F k u
      rw [map_add,map_smul,delta_even,smul_zero,add_zero]
    change u 0 + (c - u 0) * delta F k 0 = c
    rw [delta_zero,mul_one,add_sub_cancel]
  have ker : p.ker = S F k := by
    ext f
    change (m f, f 0) = 0 ↔ f 0 = 0 ∧ ∀ x, f x = f (-x)
    rw [Prod.mk_eq_zero,and_comm]
    exact and_congr_right fun _ => (Subtype.ext_iff.trans (norm_zero f))
  have d := p.finrank_range_add_finrank_ker
  have e := (S F k).finrank_quotient_add_finrank
  have size : finrank k (Functions F k) = Fintype.card F ^ 3 := by
    rw [finrank_pi,Fintype.card_fun,Fintype.card_fin]
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_self,ker,size] at d
  rw [size] at e
  unfold Extra Lower
  rw [finrank_prod,finrank_self]
  omega

variable [Fintype F] {ρ : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k}
    {ψ : F → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ t, ψ t ≠ 1)
    (odd : Odd (Fintype.card F))
    (act : ∀ i f, ρ (exchange F i) f = partialFourier ψ i f)

include add nt odd act in
theorem center_action (f : Functions F k) (x : Space F) : ρ negation f x = f (-x) := by
  have e (i : Fin 3) (v : Functions F k) (y : Space F) :
      ρ (exchange F i ^ 2) v y = v (Function.update y i (-y i)) := by
    rw [sq,map_mul,LinearEquiv.mul_apply,act,act,partial_square ψ add nt odd]
  rw [center_product,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,e,e,e]
  apply congrArg f
  funext i
  fin_cases i <;> simp

theorem three {W : Type} [AddCommGroup W] [Module k W]
    {ρ : GroupSp (Fin 3) (ZMod 3) →* Functions (ZMod 3) k ≃ₗ[k] Functions (ZMod 3) k}
    {τ : GroupSp (Fin 3) (ZMod 3) →* W ≃ₗ[k] W}
    {ψ : ZMod 3 → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ t, ψ t ≠ 1)
    (act : ∀ i f, ρ (exchange (ZMod 3) i) f = partialFourier ψ i f)
    (fix : ∀ B : Matrix (Fin 3) (Fin 3) (ZMod 3), ∀ h : B.IsSymm,
      ρ (upper B h) (delta (ZMod 3) k) = delta (ZMod 3) k)
    (bar : τ negation = 1) :
    finrank k (S (ZMod 3) k) = 13 ∧ IsEmpty (Extension ρ τ) := by
  have neg := center_action add nt (by rw [ZMod.card]; exact ⟨1,rfl⟩) act
  have d := (dimensions (ZMod 3) k (by decide)).1
  rw [ZMod.card] at d
  exact ⟨by omega,no_extension_at_three add nt act
    (delta_difference neg (by decide) fix) bar⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem five {ρ : GroupSp (Fin 3) (ZMod 5) →*
      Functions (ZMod 5) k ≃ₗ[k] Functions (ZMod 5) k}
    {ψ : ZMod 5 → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ t, ψ t ≠ 1)
    (act : ∀ i f, ρ (exchange (ZMod 5) i) f = partialFourier ψ i f)
    (fix : ∀ B : Matrix (Fin 3) (Fin 3) (ZMod 5), ∀ h : B.IsSymm,
      ρ (upper B h) (delta (ZMod 5) k) = delta (ZMod 5) k)
    (scale : ∀ f x, ρ (dilation twoUnit) f x = f ((2 : ZMod 5) • x))
    (h2 : VanishingTwo (GroupSp (Fin 3) (ZMod 5)) k) :
    finrank k (S (ZMod 5) k) = 62 ∧ finrank k (Extra (ZMod 5) k) = 64 ∧
    ∃ τ : GroupSp (Fin 3) (ZMod 5) →* Extra (ZMod 5) k ≃ₗ[k] Extra (ZMod 5) k,
      τ negation = 1 ∧ Nonempty (Extension ρ τ) := by
  have neg := center_action add nt (by rw [ZMod.card]; exact ⟨2,rfl⟩) act
  have two : (2 : ZMod 5) ≠ 0 := by decide
  obtain ⟨L⟩ := lift_exists neg two fix h2
  obtain ⟨d,e⟩ := dimensions (ZMod 5) k two
  rw [ZMod.card] at d
  exact ⟨by omega,by omega,L.moduleAction neg two,L.action_center neg two (lift_at_five scale L),
    ⟨L.extension neg two⟩⟩

end
end ACSP.Hurwitz

/-! # Detecting the full extension on the image of a homomorphism

A submodule mapping onto Y already contains the image of every
nonzero point mass, by a diagonal shear. The partial Fourier transform
of one of these has value one at zero. This supplies the missing line.
-/
namespace ACSP.Hurwitz
open Sp Sp.Parameter
noncomputable section
variable {F k : Type} [Field F] [Field k] [CharP k 2]
    {W : Type} [AddCommGroup W] [Module k W]
    {ρ : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k}
    {τ : GroupSp (Fin 3) F →* W ≃ₗ[k] W}

namespace Extension
variable (E : Extension ρ τ)

theorem ker_span {y : W} (hy : E.p y = 0) : ∃ a : k, y = a • E.q (delta F k) := by
  have m : y ∈ E.q.range := by
    rw [E.exact,Submodule.mem_comap,hy]
    exact (S F k).zero_mem
  obtain ⟨f,rfl⟩ := m
  have even : symmetrize F k f = 0 := by
    ext x
    exact (E.norm f x).symm.trans (congrFun hy x)
  refine ⟨f 0,?_⟩
  rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,E.kernel]
  refine ⟨by simp [delta_zero],(norm_zero _).mp ?_⟩
  rw [map_sub,map_smul,even,delta_even,smul_zero,sub_zero]

variable [Fintype F] [DecidableEq F] (U : Submodule k W)
    (stable : ∀ g y, y ∈ U → τ g y ∈ U)
    (onto : ∀ y, ∃ z ∈ U, E.p z = E.p y)
    (shear : ∀ x : Space F, x ≠ 0 →
      ∃ (g : GroupSp (Fin 3) F) (a : k), a ≠ 1 ∧ ρ g (delta F k) = delta F k ∧
        ρ g (Pi.single x 1) = a • Pi.single x 1)

include stable onto shear in
omit [Fintype F] in
theorem mass_mem (x : Space F) (hx : x ≠ 0) : E.q (Pi.single x 1) ∈ U := by
  obtain ⟨g,a,ne,fix,eig⟩ := shear x hx
  obtain ⟨z,hz,eq⟩ := onto (E.q (Pi.single x 1))
  obtain ⟨b,hb⟩ := E.ker_span (show E.p (z - E.q (Pi.single x 1)) = 0 by
    rw [map_sub,eq,sub_self])
  have h := U.sub_mem (stable g z hz) hz
  rw [sub_eq_iff_eq_add.mp hb,map_add,map_smul,← E.incl,← E.incl,fix,eig,map_smul,
    add_sub_add_left_eq_sub] at h
  apply (U.smul_mem_iff (sub_ne_zero.mpr ne)).mp
  rwa [sub_smul,one_smul]

include stable onto shear in
theorem off_origin (f : Functions F k) (hf : f 0 = 0) : E.q f ∈ U := by
  have eq : f = ∑ x, f x • Pi.single x (1 : k) := by
    ext y
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum]
  apply U.sum_mem
  intro x _
  rw [map_smul]
  by_cases hx : x = 0
  · rw [hx,hf,zero_smul]; exact U.zero_mem
  exact U.smul_mem _ (E.mass_mem U stable onto shear x hx)

include stable onto shear in
theorem full {ψ : F → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (act : ∀ f, ρ (exchange F 0) f = partialFourier ψ 0 f) : U = ⊤ := by
  let x : Space F := Function.update 0 0 1
  have nx : x ≠ 0 := by
    intro h
    simpa [x] using congrFun h 0
  let f := ρ (exchange F 0) (Pi.single x 1)
  have mem : E.q f ∈ U := by
    unfold f
    rw [E.incl]
    exact stable _ _ (E.mass_mem U stable onto shear x nx)
  have val : f 0 = 1 := by
    unfold f
    rw [act,partial_zero ψ add,Finset.sum_eq_single 1]
    · exact Pi.single_eq_same _ _
    · intro a _ ne
      exact Pi.single_eq_of_ne (fun e => ne (by simpa [x] using congrFun e 0)) _
    · simp
  have line : E.q (delta F k) ∈ U := by
    have h := E.off_origin U stable onto shear (f - delta F k) (by rw [Pi.sub_apply,val,delta_zero,sub_self])
    rw [map_sub] at h
    exact (U.sub_mem_iff_right mem).mp h
  apply top_unique
  intro y _
  obtain ⟨z,hz,eq⟩ := onto y
  obtain ⟨a,ha⟩ := E.ker_span (show E.p (z - y) = 0 by rw [map_sub,eq,sub_self])
  exact (U.sub_mem_iff_right hz).mp (ha.symm ▸ U.smul_mem a line)

include stable onto in
theorem full_of_formulas {ψ : F → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1)
    (diag : ∀ (i : Fin 3) (t : F), ∃ g, ∀ f x, ρ g f x = (ψ (t * (x i)^2) : k) * f x)
    (act : ∀ f, ρ (exchange F 0) f = partialFourier ψ 0 f) : U = ⊤ := by
  apply E.full U stable onto _ add act
  intro x nx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  change x i ≠ 0 at hi
  obtain ⟨a,ha⟩ := nt
  obtain ⟨g,hg⟩ := diag i (a / (x i)^2)
  have z : ψ 0 = 1 := mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])
  refine ⟨g,(ψ a).val,fun e => ha (Units.ext e),?_,?_⟩
  · ext y
    rw [hg]
    by_cases h : y = 0 <;> simp [delta,h,z]
  ext y
  rw [hg,Pi.smul_apply,smul_eq_mul]
  by_cases h : y = x
  · rw [h,div_mul_cancel₀ _ (pow_ne_zero _ hi)]
  rw [Pi.single_eq_of_ne h,mul_zero,mul_zero]

end Extension
end
end ACSP.Hurwitz
