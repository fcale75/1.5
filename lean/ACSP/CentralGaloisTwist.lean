import ACSP.WildCancellation
import ACSP.InertiaCyclotomicValue
import ACSP.QuadraticArtin
import ACSP.LocalWeilWild

/-! # A global twist killing scalar wild inertia at one odd prime

With arithmetic Frobenius, the central eigenvalue is given by the determinant
divided by the cyclotomic character. The latter is trivial on inertia here. -/
namespace ACSP.FiniteIdeles.CentralTwist
open NumberField IsDedekindDomain Hecke Matrix QuadraticForms
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero proper
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2))

def centralChar : Galois F →* Kˣ := (GeneralLinearGroup.det.comp ρ) / cyclo₂ F

def twist (n : ℕ) : Galois F →* GL (Fin 2) K where
  toFun g := GeneralLinearGroup.scalar _ (centralChar ρ g ^ n) * ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,map_mul,mul_pow,map_mul]
    have comm (a : Kˣ) : Commute (GeneralLinearGroup.scalar (Fin 2) a) (ρ g) := by
      apply Units.ext
      simp only [Units.val_mul,GeneralLinearGroup.coe_scalar]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
    rw [mul_assoc,← mul_assoc _ (ρ g), (comm _).eq, mul_assoc, mul_assoc]

omit [NumberField F] in
theorem twist_val (n : ℕ) (g : Galois F) :
    (twist ρ n g).val = (centralChar ρ g).val ^ n • (ρ g).val := by
  change (GeneralLinearGroup.scalar _ (centralChar ρ g ^ n) * ρ g).val = _
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Units.val_pow_eq_pow_val,
    Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,one_mul]

omit [NumberField F] in
theorem twist_trace (n : ℕ) (g : Galois F) :
    (twist ρ n g).val.trace = (centralChar ρ g).val ^ n * (ρ g).val.trace := by
  rw [twist_val,trace_smul,smul_eq_mul]

omit [NumberField F] in
theorem twist_continuous (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) (n : ℕ)
    (i j : Fin 2) : Continuous (fun g => (twist ρ n g).val i j) := by
  have h : Continuous (fun g => (centralChar ρ g).val) := by
    simp only [centralChar,MonoidHom.div_apply,Units.val_div_eq_div_val,
      MonoidHom.comp_apply,GeneralLinearGroup.val_det_apply]
    exact (continuous_matrix ct).matrix_det.div cyclo_continuous fun g => (cyclo₂ F g).ne_zero
  simp only [twist_val,Matrix.smul_apply,smul_eq_mul]
  exact (h.pow n).mul (ct i j)

theorem twist_unramified (n : ℕ) (hv : AwayFromTwo v) (h : (R).inertia v ≤ ρ.ker) :
    (R).inertia v ≤ (twist ρ n).ker := by
  intro g hg
  have e := MonoidHom.mem_ker.mp (cyclo_unramified (R) (fun _ => rfl) hv hg)
  apply MonoidHom.mem_ker.mpr
  change GeneralLinearGroup.scalar _ (centralChar ρ g ^ n) * ρ g = 1
  simp [centralChar,e,MonoidHom.mem_ker.mp (h hg)]

theorem odd_away (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal) : AwayFromTwo v := by
  rw [awayFromTwo_iff]
  intro two
  obtain ⟨k,rfl⟩ := odd
  have one := v.asIdeal.sub_mem over (v.asIdeal.mul_mem_right (k : 𝓞 F) two)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_sub_cancel_left] at one
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr one)

theorem tame_twist (prime : p.Prime) (odd : Odd p)
    (over : (p : 𝓞 F) ∈ v.asIdeal) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (sc : WildReciprocity.Scalar (R) v ρ) :
    ∃ n : ℕ, Nat.card (ρ.comp ((R).wild v).subtype).range = 2*n+1 ∧
      (R).wild v ≤ (twist ρ n).ker := by
  let σ := ρ.comp ((R).wild v).subtype
  have lc := (R).smooth_at_odd prime odd over ρ ct
  let N : OpenNormalSubgroup ((R).wild v) := ⟨⟨σ.ker,lc.isOpen_fiber 1⟩,σ.normal_ker⟩
  obtain ⟨b,hb⟩ := (R).powers v p prime over N
  have o : Odd σ.ker.index := by
    change σ.ker.index = p^b at hb
    rw [hb]
    exact odd.pow
  obtain ⟨n,hn⟩ := o
  refine ⟨n,(Subgroup.index_ker σ).symm.trans hn,fun g hg => MonoidHom.mem_ker.mpr ?_⟩
  have hi : g ∈ (R).inertia v := by
    obtain ⟨a,ha,eq⟩ := hg
    exact ⟨a,LocalInertia.wild_inertia ha,eq⟩
  have e := MonoidHom.mem_ker.mp (cyclo_unramified (R) (fun _ => rfl) (odd_away odd over) hi)
  have pow : (ρ g).val ^ (2*n+1) = 1 := by
    have t := MonoidHom.mem_ker.mp (σ.ker.pow_index_mem ⟨g,hg⟩)
    rw [hn,map_pow] at t
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val t)
  obtain ⟨a,ha⟩ := sc ⟨g,hg⟩
  change (ρ g).val = _ at ha
  apply Units.ext
  rw [twist_val,centralChar,MonoidHom.div_apply,e,div_one,MonoidHom.comp_apply,
    GeneralLinearGroup.val_det_apply,ha,det_smul,Fintype.card_fin,det_one,mul_one,
    smul_smul,← pow_mul,← pow_succ]
  rwa [ha,smul_pow,one_pow] at pow

end
end ACSP.FiniteIdeles.CentralTwist
