module

public import CrossZero.LVResidual

@[expose] public section

/-! The two affine factors of the Lotka–Volterra quadratic when v < 0.
Under drift the normal speed on either line is constant. Use the one
whose slope has the sign of the drift. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params.LV
variable {p : Params} {v r : ℝ} {Γ : Orbit}

def wall (v r : ℝ) (z : Plane) := U v (q z) + r*z.1

lemma wall_deriv (h : locus p v) (hr : r^2 - p.b*r + p.B = 0)
    {γ : ℝ → Plane} {t : ℝ} (hd : HasDerivAt γ (p.field.eval (γ t)) t) :
    HasDerivAt (wall v r ∘ γ)
      ((r*A v (q (γ t)) + p.B*(γ t).1) * wall v r (γ t) + v*p.δ*1^2) t := by
  have hx := deriv_x hd
  rw [hor h] at hx
  refine (((deriv_q hd).const_mul v).const_add 1 |>.add (hx.const_mul r)).congr_deriv ?_
  simp only [wall,A,U]
  linear_combination -(1-(1+v)*q (γ t))*(γ t).1 * hr - (γ t).1*q (γ t) * h.2.1

lemma wall_bound (h : locus p v) (hr : r^2 - p.b*r + p.B = 0)
    (hΓ : IsPeriodicOrbit p.field Γ) (hw : ∃ z ∈ Γ, 0 < wall v r z) :
    ∀ z ∈ Γ, 0 ≤ wall v r z := by
  obtain ⟨γ,T,hT,hd,hp,rfl,_⟩ := hΓ
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hw
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : Continuous (fun t => r*A v (q (γ t)) + p.B*(γ t).1) := by unfold A; fun_prop
  have hm := periodic_one_side (f := wall v r ∘ γ) (u := fun _ => 1) (c := v*p.δ)
    hT (fun t => congrArg (wall v r) (hp t)) hg (fun t => wall_deriv h hr (hd t))
  rintro _ ⟨t,rfl⟩
  exact le_of_not_gt fun ht => hm ⟨⟨t,ht⟩,s,hs⟩

lemma root_pos {B b : ℝ} (hB : |B| ≤ 1/16) (hb : |b| ≤ 1/16)
    (hv : |v| ≤ 1/64) (h : B*(1+2*v) = v) (hn : v < 0) :
    ∃ r ∈ Icc (-v) (1/2), r^2 - b*r + B = 0 := by
  have hB' : B < 0 := neg_of_mul_neg_left (h.trans_lt hn) (by linarith [(abs_le.mp hv).1])
  have hl : B ≤ v := by nlinarith
  have ha : -v ≤ 1/2 := by linarith [(abs_le.mp hv).1]
  refine intermediate_value_Icc ha
    (show ContinuousOn (fun r => r^2 - b*r + B) (Icc (-v) (1/2)) by fun_prop) ?_
  exact ⟨by nlinarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2,(abs_le.mp hB).1]⟩

lemma root (h : locus p v) (hf : flat p v) (hn : v < 0) :
    ∃ r : ℝ, |r| ≤ 1/2 ∧ -v * |p.δ| ≤ r*p.δ ∧ r^2 - p.b*r + p.B = 0 := by
  rcases le_total 0 p.δ with hδ|hδ
  · obtain ⟨r,hr,he⟩ := root_pos hf.2.1 hf.2.2.1 hf.1 h.2.1 hn
    rw [abs_of_nonneg hδ]
    exact ⟨r,abs_le.mpr ⟨by linarith [hr.1],hr.2⟩,mul_le_mul_of_nonneg_right hr.1 hδ,he⟩
  obtain ⟨r,hr,he⟩ := root_pos (b := -p.b) hf.2.1 (by simpa using hf.2.2.1) hf.1 h.2.1 hn
  rw [abs_of_nonpos hδ]
  exact ⟨-r,abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩,by nlinarith [hr.1],
    by linarith⟩

lemma wall_low (hf : flat p v) (hr : |r| ≤ 1/2) {z : Plane} (hx : |z.1| ≤ 1/2)
    (hq : q z ∈ Icc 0 2) : 0 < wall v r z := by
  have ha : |r*z.1| ≤ 1/2*(1/2) := by
    rw [abs_mul]
    exact mul_le_mul hr hx (abs_nonneg _) (by norm_num)
  have hb : |v*q z| ≤ 1/64*2 := by
    rw [abs_mul,abs_of_nonneg hq.1]
    exact mul_le_mul hf.1 hq.2 hq.1 (by norm_num)
  unfold wall U
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).1]

lemma cap (h : locus p v) (hf : flat p v) (hn : v < 0)
    (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z)
    (hw : ∃ z ∈ Γ, |z.1| ≤ 1/2 ∧ q z ≤ 2) :
    -v * |p.δ| ≤ U v (Qmax Γ) * Qmax Γ := by
  obtain ⟨r,hr,hd,he⟩ := root h hf hn
  obtain ⟨z,hz,hx,hq⟩ := hw
  have hb := wall_bound h he hΓ ⟨z,hz,wall_low hf hr hx ⟨(hp _ hz).le,hq⟩⟩
  obtain ⟨w,hwm,hw',hm⟩ := hΓ.max_spec
  have ht := q_turn_eq hΓ hwm (Or.inl hm)
  have ha := mul_nonneg (hb _ hwm) (hp _ hwm).le
  rw [← hw']
  unfold wall at ha
  exact hd.trans (by linarith [congrArg (fun x => r*x) ht])

end CrossZero.Params.LV
