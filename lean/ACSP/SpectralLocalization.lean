import ACSP.SpectralPowers

/-! # Localization at an ideal of the spectral centre and at Hecke ideals above it -/
namespace ACSP.Picard
noncomputable section
variable {Z R k V : Type} [CommRing Z] [CommRing R] [Field k] [AddCommGroup V]

theorem localization_zero_iff (D : Submonoid R) (V : Type) [AddCommGroup V] [Module R V] :
    Subsingleton (LocalizedModule D V) ↔ ∀ x : V, ∃ u : D, u.val • x = 0 := by
  constructor
  · intro h x
    have e : LocalizedModule.mk x (1 : D) = LocalizedModule.mk (0 : V) 1 := h.elim _ _
    obtain ⟨u,hu⟩ := LocalizedModule.mk_eq.mp e
    rw [one_smul,one_smul,smul_zero] at hu
    exact ⟨u,hu⟩
  intro kill
  have aux (v : LocalizedModule D V) : v = 0 := by
    induction v using LocalizedModule.induction_on with
    | _ x s =>
      obtain ⟨u,hu⟩ := kill x
      rw [← LocalizedModule.zero_mk s]
      refine LocalizedModule.mk_eq.mpr ⟨u,?_⟩
      rw [smul_comm u s,show u • x = 0 from hu,smul_zero,smul_zero]
  exact ⟨fun x y => (aux x).trans (aux y).symm⟩

variable [Module k V] (f : Z →+* R) (a : R →+* Module.End k V)
    (b : Z →+* Module.End k V) (compat : ∀ z x, a (f z) x = b z x)
    (θ : Z →+* k)

def operatorAnnihilator (a : R →+* Module.End k V) (x : V) : Ideal R where
  carrier := {r | a r x = 0}
  zero_mem' := by change a 0 x = 0; rw [map_zero]; rfl
  add_mem' := by
    intro r s hr hs
    change a (r+s) x = 0
    rw [map_add,LinearMap.add_apply,show a r x = 0 from hr,show a s x = 0 from hs,add_zero]
  smul_mem' := by
    intro r s hs
    change a (r*s) x = 0
    rw [map_mul,Module.End.mul_apply,show a s x = 0 from hs,map_zero]

include compat in
theorem spectral_implies_above
    (van : letI : Module Z V := Module.compHom V b
           Subsingleton (LocalizationAt θ V))
    (M : Ideal R) [M.IsMaximal] (eq : M.comap f = RingHom.ker θ) :
    letI : Module R V := Module.compHom V a
    Subsingleton (LocalizedModule M.primeCompl V) := by
  let _ : Module Z V := Module.compHom V b
  let _ : Module R V := Module.compHom V a
  apply (localization_zero_iff M.primeCompl V).mpr
  intro x
  obtain ⟨z,h⟩ := (localization_zero_iff (denominators θ) V).mp van x
  have out : f z.val ∉ M := by
    intro m
    exact z.property (RingHom.mem_ker.mp (eq ▸ (show z.val ∈ M.comap f from m)))
  exact ⟨⟨f z.val,out⟩,(compat z.val x).trans h⟩

include compat in
theorem spectral_of_above [(RingHom.ker θ).IsMaximal]
    (rep : ∀ z x, ∃ m n : ℕ, 0 < n ∧ (b z ^ (m+n)) x = (b z ^ m) x)
    (van : ∀ M : Ideal R, ∀ [_h : M.IsMaximal], M.comap f = RingHom.ker θ →
      letI : Module R V := Module.compHom V a
      Subsingleton (LocalizedModule M.primeCompl V)) :
    letI : Module Z V := Module.compHom V b
    Subsingleton (LocalizationAt θ V) := by
  let _ : Module Z V := Module.compHom V b
  let _ : Module R V := Module.compHom V a
  apply (localization_zero_iff (denominators θ) V).mpr
  intro x
  by_contra bad
  have live : (operatorAnnihilator a x).comap f ≤ RingHom.ker θ := by
    intro z hz
    rw [RingHom.mem_ker]
    by_contra ne
    exact bad ⟨⟨z,ne⟩,(compat z x).symm.trans hz⟩
  have per (z : Z) : ∃ m n : ℕ, 0 < n ∧ f z ^ (m+n) - f z ^ m ∈ operatorAnnihilator a x := by
    obtain ⟨m,n,pos,h⟩ := rep z x
    refine ⟨m,n,pos,?_⟩
    change a (f z ^ (m+n) - f z ^ m) x = 0
    rw [map_sub,map_pow,map_pow,LinearMap.sub_apply,show a (f z) = b z from
      LinearMap.ext (compat z),h,sub_self]
  obtain ⟨M,max,eq,le⟩ := maximal_above_class f _ _ live per
  obtain ⟨u,h⟩ := (localization_zero_iff M.primeCompl V).mp (van M eq) x
  exact u.property (le h)

end
end ACSP.Picard
