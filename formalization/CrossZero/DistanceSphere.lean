module

public import CrossZero.DistanceUndo

@[expose] public section

/-! Spherical coordinates of a moving point in the original field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

def lat (P : PoincareDisc) := P.val 1
def alt (P : PoincareDisc) := P.val 2
def length (x c : ℝ) := Real.sqrt (x^2+c^2)

lemma length_pos (x : ℝ) {c : ℝ} (hc : 0 < c) : 0 < length x c := by
  unfold length
  positivity

lemma length_sq (x c : ℝ) : length x c ^ 2 = x^2+c^2 := Real.sq_sqrt (by positivity)

def disc (X : QuadField) (z : Plane) := poincareEmbed (undo X z)

lemma restore_lat (X : QuadField) (z : Plane) :
    lat (poincareEmbed (restore X z)) = lat (disc X z) := by
  unfold restore turnSide
  split
  · simp [Params.reflect,lat,poincareEmbed,disc]
  rfl

lemma restore_alt (X : QuadField) (z : Plane) :
    alt (poincareEmbed (restore X z)) = alt (disc X z) := by
  unfold restore turnSide
  split
  · simp [Params.reflect,alt,poincareEmbed,disc]
  rfl

def den (h : ℝ) (w : Plane) := Real.sqrt (h^2+(h*w.1)^2+(h*w.2)^2)

lemma den_eq {h : ℝ} (hh : 0 < h) (w : Plane) :
    den h w = h*Real.sqrt (1+w.1^2+w.2^2) := by
  rw [den,show h^2+(h*w.1)^2+(h*w.2)^2 = h^2*(1+w.1^2+w.2^2) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hh.le]

lemma alt_eq {h : ℝ} (hh : 0 < h) (w : Plane) :
    alt (poincareEmbed w)/h = 1/den h w := by
  rw [den_eq hh]
  simp only [alt,poincareEmbed,vec3_2]
  field_simp

lemma lat_eq {h : ℝ} (hh : 0 < h) (w : Plane) :
    lat (poincareEmbed w) = h*w.2/den h w := by
  rw [den_eq hh,mul_div_mul_left _ _ hh.ne']
  rfl

structure Direction {ι : Type*} (F : Filter ι) (P : ι → PoincareDisc)
    (h : ι → ℝ) (x c : ℝ) : Prop where
  vertical : Tendsto (fun i => lat (P i)) F (𝓝 (c/length x c))
  scale : Tendsto (fun i => alt (P i)/h i) F (𝓝 (1/length x c))
  zero : Tendsto (fun i => alt (P i)) F (𝓝 0)

variable {ι : Type*} {F : Filter ι} {w : ι → Plane} {h D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {x c : ℝ}

lemma sphere_limit (hh : Tendsto h F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < h i) (hc : 0 < c)
    (hw : Tendsto (fun i => h i • w i) F (𝓝 (x,c))) :
    Direction F (fun i => poincareEmbed (w i)) h x c := by
  have hx : Tendsto (fun i => h i*(w i).1) F (𝓝 x) := hw.fst_nhds
  have hy : Tendsto (fun i => h i*(w i).2) F (𝓝 c) := hw.snd_nhds
  have hd : Tendsto (fun i => den (h i) (w i)) F (𝓝 (length x c)) := by
    simpa [den,length] using (((hh.pow 2).add (hx.pow 2)).add (hy.pow 2)).sqrt
  have hl := (length_pos x hc).ne'
  have hu : Tendsto (fun i => alt (poincareEmbed (w i))/h i) F (𝓝 (1/length x c)) :=
    (tendsto_const_nhds.div hd hl).congr' (hp.mono fun i hi => (alt_eq hi _).symm)
  refine ⟨(hy.div hd hl).congr' (hp.mono fun i hi => (lat_eq hi _).symm),hu,?_⟩
  have hm := hu.mul hh
  rw [mul_zero] at hm
  exact hm.congr' (hp.mono fun _ hi => div_mul_cancel₀ _ hi.ne')

lemma disc_limit (hY : Tendsto Y F (𝓝 (X_B 0))) (hh : Tendsto h F (𝓝 0))
    (hp : ∀ᶠ i in F, 0 < h i) (hc : 0 < c) (hw : Tendsto (fun i => h i • w i) F (𝓝 (x,c))) :
    Direction F (fun i => disc (Y i) (w i)) h x c := by
  have h := sphere_limit hh hp hc (restore_limit hY hh hw)
  exact ⟨by simpa only [restore_lat] using h.vertical,by simpa only [restore_alt] using h.scale,
    by simpa only [restore_alt] using h.zero⟩

end CrossZero.Distance
