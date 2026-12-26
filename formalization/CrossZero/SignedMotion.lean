module

public import CrossZero.Excursion

@[expose] public section

/-! The height of a trapped intermediate trajectory necessarily
returns from below. Both orientations of the original time are covered. -/

noncomputable section
open Filter Set Topology
namespace CrossZero.Params

def vel (p : Params) (σ : ℝ) (z : Plane) := σ * speed p.δ z
def acc (p : Params) (σ : ℝ) (z : Plane) :=
  σ^2 * ((p.field.eval z).1 * q z + z.1 * speed p.δ z)

variable {p : Params} {σ : ℝ} {γ : ℝ → Plane} {K : Orbit}

lemma signed_derivatives {t : ℝ} (hd : HasDerivAt γ ((σ • p.field).eval (γ t)) t) :
    HasDerivAt (fun s => q (γ s)) (p.vel σ (γ t)) t ∧
      HasDerivAt (fun s => p.vel σ (γ s)) (p.acc σ (γ t)) t := by
  have hq : HasDerivAt (fun s => q (γ s)) (p.vel σ (γ t)) t := by
    have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    rw [QuadField.eval_smul,field,Y_eval] at hs
    exact hs.const_add 1
  refine ⟨hq,(((((deriv_x hd).mul hq).add_const p.δ).const_mul σ)).congr_deriv ?_⟩
  rw [QuadField.eval_smul,Prod.smul_fst,smul_eq_mul]
  unfold vel acc
  ring

@[fun_prop] lemma vel_cont (p : Params) (σ : ℝ) : Continuous (p.vel σ) := by
  unfold vel
  fun_prop

@[fun_prop] lemma acc_cont (p : Params) (σ : ℝ) : Continuous (p.acc σ) := by
  unfold acc
  simp only [field,Y_eval]
  fun_prop

/-- On each zero of velocity, the acceleration points towards the
middle range. For this reason (1-q) times the velocity is increasing
at such points. -/
lemma both_signs (hc : IsCompact K) (hK : ∀ t ≥ 0, γ t ∈ K)
    (hd : ∀ t ≥ 0, HasDerivAt γ ((σ • p.field).eval (γ t)) t)
    (hs : ∀ z ∈ K, p.vel σ z = 0 → 0 < (1-q z)*p.acc σ z)
    {s : ℝ} (h₀ : 0 ≤ s) :
    (∃ t > s, p.vel σ (γ t) < 0) ∧ (∃ t > s, 0 < p.vel σ (γ t)) := by
  let V := fun z => (1-q z) * p.vel σ z
  let A := fun z => (1-q z)*p.acc σ z - (p.vel σ z)^2
  have hv : Continuous V := by unfold V; fun_prop
  have ha : Continuous A := by unfold A; fun_prop
  have hh (z) (hz : z ∈ K) (he : p.vel σ z = 0) : 0 < A z := by
    simpa [A,he] using hs z hz he
  have hd' (t) (ht : 0 ≤ t) : HasDerivAt (fun r => V (γ r)) (A (γ t)) t := by
    obtain ⟨hq,hw⟩ := signed_derivatives (hd t ht)
    refine ((hq.const_sub 1).mul hw).congr_deriv ?_
    simp only [A]
    ring
  refine ⟨later_negative hc continuous_q (vel_cont _ _) hv ha hh hK
    (fun t ht => (signed_derivatives (hd t ht)).1) hd' h₀,?_⟩
  obtain ⟨t,ht,he⟩ := later_negative hc continuous_q.neg (vel_cont p σ).neg hv ha
    (fun z hz he => hh _ hz (neg_eq_zero.mp he)) hK
    (fun t ht => (signed_derivatives (hd t ht)).1.neg) hd' h₀
  exact ⟨t,ht,neg_neg_iff_pos.mp he⟩

lemma deep_excursion (hc : IsCompact K) (hK : ∀ t ≥ 0, γ t ∈ K)
    (hd : ∀ t ≥ 0, HasDerivAt γ ((σ • p.field).eval (γ t)) t)
    (hs : ∀ z ∈ K, p.vel σ z = 0 →
      (q z < 1/2 ∧ 0 < p.acc σ z) ∨ (4 < q z ∧ p.acc σ z < 0))
    (hstart : 1/2 < q (γ 0)) :
    ∃ l > 0, ∃ r > l, q (γ l) = 1/2 ∧ q (γ r) = 1/2 ∧
      p.vel σ (γ l) ≤ 0 ∧ 0 ≤ p.vel σ (γ r) ∧ ∀ t ∈ Ioo l r, q (γ t) < 1/2 := by
  have hu (z) (hz : z ∈ K) (hv : p.vel σ z = 0) : 0 < (1-q z)*p.acc σ z := by
    rcases hs _ hz hv with ⟨h,e⟩|⟨h,e⟩
    · exact mul_pos (by linarith) e
    · exact mul_pos_of_neg_of_neg (by linarith) e
  have he := fun {s : ℝ} (h₀ : 0 ≤ s) => both_signs hc hK hd hu h₀
  obtain ⟨a,ha,hva⟩ := (he le_rfl).1
  obtain ⟨b,hb,hvb⟩ := (he ha.le).2
  obtain ⟨c,hc',hvc⟩ := (he (ha.trans hb).le).1
  obtain ⟨m,hm,hem,ham,_⟩ := first_up hb hva hvb
    (fun t ht => (signed_derivatives (hd t (ha.le.trans ht.1))).2)
  obtain ⟨n,hn,hen,han,_⟩ := last_down hc' hvb hvc
    (fun t ht => (signed_derivatives (hd t ((ha.trans hb).le.trans ht.1))).2)
  have hm' := ha.trans hm.1
  have hmn := hm.2.trans hn.1
  have hlow := ((hs _ (hK m hm'.le) hem).resolve_right fun h => h.2.not_ge ham).1
  have hhigh := ((hs _ (hK n (hm'.trans hmn).le) hen).resolve_left fun h => h.2.not_ge han).1
  obtain ⟨l,hl,r,hr,hq⟩ := excursion hm' hmn hstart hlow
    ((show (1:ℝ)/2 < 4 by norm_num).trans hhigh) (fun t ht => (signed_derivatives (hd t ht.1)).1)
  exact ⟨l,hl.1,r,hl.2.trans hr.1,hq⟩

end CrossZero.Params
