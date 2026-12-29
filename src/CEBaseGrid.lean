import CEAxis
namespace FourthEleven
set_option maxRecDepth 47000
set_option maxHeartbeats 9000000

def interval (l t : ℤ) : List ℤ :=
  (List.range (t+1-l).toNat).map fun (i : ℕ) => l+(i:ℤ)

theorem mem_I {l t i : ℤ} (h : l ≤ i) (h' : i≤t) : i ∈ interval l t := by
  unfold interval
  refine List.mem_map.mpr ⟨(i-l).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

def rectangle (lo hi bot top : ℤ) : List G :=
  (interval lo hi).flatMap fun i => (interval bot top).map fun j => ⟨i,j⟩

theorem mem_R {l h a b : ℤ} {u : G} (hx : l≤u.re ∧ u.re≤h) (hy : a≤u.im ∧ u.im≤b) :
    u ∈ rectangle l h a b :=
  List.mem_flatMap.mpr ⟨_,mem_I hx.1 hx.2,List.mem_map.mpr ⟨_,mem_I hy.1 hy.2,rfl⟩⟩

theorem grid_cut {u : G} {k : ℕ} (h : N u<(k+1)^2) :
    -(k:ℤ)≤u.re ∧ u.re≤k ∧ -(k:ℤ)≤u.im ∧ u.im≤k := by
  have a : (N u:ℤ)<((k:ℤ)+1)^2 := by exact_mod_cast h
  rw [N,GaussianInt.abs_natCast_norm,Zsqrtd.norm_def] at a
  have clip (x : ℤ) (h : x^2<((k:ℤ)+1)^2) : -(k:ℤ)≤x ∧ x≤k := by
    by_contra! ht
    rcases lt_or_ge x (-(k:ℤ)) with e|e
    · have u : x≤ -((k:ℤ)+1) := by omega
      nlinarith
    · have u : (k:ℤ)+1≤x := by omega
      nlinarith
  exact ⟨(clip u.re (by nlinarith [sq_nonneg u.im])).1,
    (clip u.re (by nlinarith [sq_nonneg u.im])).2,clip u.im (by nlinarith [sq_nonneg u.re])⟩

namespace Axis

variable {k i j l : ℕ} {c p q b r s n : G} {f : Form}

def okFactor (x : G) : Bool := decide (x=1 ∨ (N x).Prime)

def validB (b r s : G) : Bool :=
  okFactor r && okFactor s && divides r b && divides s b && divides b ((3*r*s)^4)

theorem valid_of {b r s : G} (h : validB b r s = true) : Valid b r s := by
  simp only [validB,okFactor,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,divides_ok h.1.1.2,divides_ok h.1.2,divides_ok h.2⟩

def terms (x : G) := if x=1 then 1 else 18

def clean (r n : G) : Bool := decide (r=1) || !divides r n

private theorem flipB {x : Bool} (h : x=true → False) : (!x)=true := by cases x <;> simp_all

theorem clean_ok (hr : Factor r) (hn : IsCoprime r n) : clean r n=true := by
  simp only [clean,Bool.or_eq_true,decide_eq_true_eq]
  rcases hr with e|e
  · exact .inl e
  right
  apply flipB
  intro t
  exact ((ofNorm e).coprime_iff_not_dvd.mp hn) (divides_ok t)

def disk (r s : G) : List G :=
  (rectangle (-10) 10 (-10) 10).filter fun z =>
    decide (0<N z ∧ N z≤120) && !divides 3 z && clean r z && clean s z

theorem inDisk (v : Valid b r s) (d : Base b r s c n i j l)
    (cz : c≠0) (hn : N n ≤120) : n ∈ disk r s := by
  have dn : n∣c := ⟨r^i*s^j*3^l,by rw [d.eq];ring⟩
  have np := normNonzero (ne_zero_of_dvd_ne_zero cz dn)
  have u := grid_cut (u:=n) (k:=10) (by omega)
  refine List.mem_filter.mpr ⟨mem_R (by norm_num at u;omega) (by norm_num at u;omega),?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨np,hn⟩,flipB (fun e => (three.coprime_iff_not_dvd.mp d.co3) (divides_ok e))⟩,
    clean_ok v.1 d.cor⟩,clean_ok v.2.1 d.cos⟩

def series (r s : G) : List (ℕ × ℕ × ℕ) :=
  ((List.range (terms r)).flatMap fun i =>
    (List.range (terms s)).flatMap fun j =>
      (List.range 6).map fun l => (i,j,l)).filter fun a =>
    decide (N r^a.1*N s^a.2.1*9^a.2.2≤203739)

theorem inSeries (d : Base b r s c n i j l) (cz : c≠0) (hm : N c≤203739) :
    (i,j,l)∈series r s := by
  have hi := d.ir
  have hj := d.js
  have hl := d.ll
  have ir := d.ur
  have js := d.us
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ?_,
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr ?_,List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩⟩⟩,?_⟩
  · unfold terms;split <;> simp_all <;> omega
  · unfold terms;split <;> simp_all <;> omega
  · have dv : r^i*s^j*3^l∣c := ⟨n,by rw [d.eq];ring⟩
    have hh := (normDvd cz dv).trans hm
    simp only [normMul,normPow,show N 3=9 by decide] at hh
    exact decide_eq_true hh
end Axis
end FourthEleven
