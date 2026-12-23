import ACSP.HurwitzPowerSites

/-! # A comparison over the original coefficient field -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D : Formulas F k) {t : k} (root : t^2+t+1 = 0)
local notation "q₀" => Fintype.card F
local notation "d₀" => Formula.degree (Fintype.card F)

omit [N.Normal] in
theorem tables_at_sites {p n : ℕ} (card : q₀ = p) (hp : p = 3 ∨ p = 5)
    (size : count p = n * Formula.degree p) (hn : 0 < n) (rank : finrank k (Y F k) = n)
    (a : k) (poly : a^Formula.degree p = 1+a) (ht : t = a^(if p = 3 then 1 else 5))
    (x : ℕ → Space F) (zero : x 0 = 0) (b : ℕ → Y F k)
    (site : PowerSites a x b n (Formula.degree p))
    (first : ColumnIdentity (R.coefficients (evenAction C D) (character t root))
      b (count p) (Formula.column p)) : Tables R C D t root := by
  subst p
  let _ : Algebra (ZMod 2) k := (ZMod.castHom (dvd_refl 2) k).toAlgebra
  have hd : d₀ = 2 ∨ d₀ = 4 := by unfold Formula.degree; split <;> simp
  obtain ⟨u,hu⟩ := digit_power_basis a hd poly
  obtain ⟨hb,c,origin,hc⟩ := basis_from_sites hn (by omega : 0 < d₀) rank a x zero b site
  exact tables_from_first R C D root hp a poly ht u hu size hn c origin b hb hc first

end
end ACSP.Hurwitz.FiniteModel
