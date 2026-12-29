import GBStripBridge
import Conjectures.GaussianBeal.HeleniusUnique.StripTable
namespace GBCrowdBits.Thirteen
open GBStrip
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
set_option Elab.async false

def gate (_ t : ℕ) : Bool :=
  decide (2 ≤ t) && (if 2 ∣ t then decide (t^13 < 2^106) else decide (t^13 < 2^108))

def targets := catalogue [13] 17 gate

private def block000 : List Box := [t000,t001,t002]

private theorem block000_ok : block000.all ready = true := by decide +kernel

private def block001 : List Box := [t003,t004,t005]

private theorem block001_ok : block001.all ready = true := by decide +kernel

private def block002 : List Box := [t006,t007,t008]

private theorem block002_ok : block002.all ready = true := by decide +kernel

private def block003 : List Box := [t009,t010,t011]

private theorem block003_ok : block003.all ready = true := by decide +kernel

private def block004 : List Box := [t012,t013,t014]

private theorem block004_ok : block004.all ready = true := by decide +kernel

private def block005 : List Box := [t015,t016,t017]

private theorem block005_ok : block005.all ready = true := by decide +kernel

private def block006 : List Box := [t018,t019,t020]

private theorem block006_ok : block006.all ready = true := by decide +kernel

private def block007 : List Box := [t021,t022,t023]

private theorem block007_ok : block007.all ready = true := by decide +kernel

private def block008 : List Box := [t024,t025,t026]

private theorem block008_ok : block008.all ready = true := by decide +kernel

private def block009 : List Box := [t027,t028,t029]

private theorem block009_ok : block009.all ready = true := by decide +kernel

private def block010 : List Box := [t030,t031,t032]

private theorem block010_ok : block010.all ready = true := by decide +kernel

private def block011 : List Box := [t033,t034,t035]

private theorem block011_ok : block011.all ready = true := by decide +kernel

private def block012 : List Box := [t036,t037,t038]

private theorem block012_ok : block012.all ready = true := by decide +kernel

private def block013 : List Box := [t039,t040,t041]

private theorem block013_ok : block013.all ready = true := by decide +kernel

private def block014 : List Box := [t042,t043,t044]

private theorem block014_ok : block014.all ready = true := by decide +kernel

private def block015 : List Box := [t045,t046,t047]

private theorem block015_ok : block015.all ready = true := by decide +kernel

private def block016 : List Box := [t048,t049,t050]

private theorem block016_ok : block016.all ready = true := by decide +kernel

private def block017 : List Box := [t051,t052,t053]

private theorem block017_ok : block017.all ready = true := by decide +kernel

private def block018 : List Box := [t054,t055,t056]

private theorem block018_ok : block018.all ready = true := by decide +kernel

private def block019 : List Box := [t057,t058,t059]

private theorem block019_ok : block019.all ready = true := by decide +kernel

private def block020 : List Box := [t060,t061,t062]

private theorem block020_ok : block020.all ready = true := by decide +kernel

private def block021 : List Box := [t063,t064,t065]

private theorem block021_ok : block021.all ready = true := by decide +kernel

private def block022 : List Box := [t066,t067,t068]

private theorem block022_ok : block022.all ready = true := by decide +kernel

private def block023 : List Box := [t069,t070,t071]

private theorem block023_ok : block023.all ready = true := by decide +kernel

private def block024 : List Box := [t072,t073,t074]

private theorem block024_ok : block024.all ready = true := by decide +kernel

private def block025 : List Box := [t075,t076,t077]

private theorem block025_ok : block025.all ready = true := by decide +kernel

private def block026 : List Box := [t078,t079,t080]

private theorem block026_ok : block026.all ready = true := by decide +kernel

private def block027 : List Box := [t081,t082,t083]

private theorem block027_ok : block027.all ready = true := by decide +kernel

private def block028 : List Box := [t084,t085,t086]

private theorem block028_ok : block028.all ready = true := by decide +kernel

private def block029 : List Box := [t087,t088,t089]

private theorem block029_ok : block029.all ready = true := by decide +kernel

private def block030 : List Box := [t090,t091,t092]

private theorem block030_ok : block030.all ready = true := by decide +kernel

private def block031 : List Box := [t093,t094,t095]

private theorem block031_ok : block031.all ready = true := by decide +kernel

private def block032 : List Box := [t096,t097,t098]

private theorem block032_ok : block032.all ready = true := by decide +kernel

private def block033 : List Box := [t099,t100,t101]

private theorem block033_ok : block033.all ready = true := by decide +kernel

private def block034 : List Box := [t102,t103,t104]

private theorem block034_ok : block034.all ready = true := by decide +kernel

private def block035 : List Box := [t105,t106,t107]

private theorem block035_ok : block035.all ready = true := by decide +kernel

private def block036 : List Box := [t108,t109,t110]

private theorem block036_ok : block036.all ready = true := by decide +kernel

private def block037 : List Box := [t111,t112,t113]

private theorem block037_ok : block037.all ready = true := by decide +kernel

private def block038 : List Box := [t114,t115,t116]

private theorem block038_ok : block038.all ready = true := by decide +kernel

private def block039 : List Box := [t117,t118,t119]

private theorem block039_ok : block039.all ready = true := by decide +kernel

private def block040 : List Box := [t120,t121,t122]

private theorem block040_ok : block040.all ready = true := by decide +kernel

private def block041 : List Box := [t123,t124,t125]

private theorem block041_ok : block041.all ready = true := by decide +kernel

private def block042 : List Box := [t126,t127,t128]

private theorem block042_ok : block042.all ready = true := by decide +kernel

private def boxes : List Box := block000 ++ block001 ++ block002 ++ block003 ++ block004 ++ block005 ++ block006 ++ block007 ++ block008 ++ block009 ++ block010 ++ block011 ++ block012 ++ block013 ++ block014 ++ block015 ++ block016 ++ block017 ++ block018 ++ block019 ++ block020 ++ block021 ++ block022 ++ block023 ++ block024 ++ block025 ++ block026 ++ block027 ++ block028 ++ block029 ++ block030 ++ block031 ++ block032 ++ block033 ++ block034 ++ block035 ++ block036 ++ block037 ++ block038 ++ block039 ++ block040 ++ block041 ++ block042

private theorem all_ok : boxes.all ready = true := by
  simp only [boxes,List.all_append,Bool.and_true,
    block000_ok,
    block001_ok,
    block002_ok,
    block003_ok,
    block004_ok,
    block005_ok,
    block006_ok,
    block007_ok,
    block008_ok,
    block009_ok,
    block010_ok,
    block011_ok,
    block012_ok,
    block013_ok,
    block014_ok,
    block015_ok,
    block016_ok,
    block017_ok,
    block018_ok,
    block019_ok,
    block020_ok,
    block021_ok,
    block022_ok,
    block023_ok,
    block024_ok,
    block025_ok,
    block026_ok,
    block027_ok,
    block028_ok,
    block029_ok,
    block030_ok,
    block031_ok,
    block032_ok,
    block033_ok,
    block034_ok,
    block035_ok,
    block036_ok,
    block037_ok,
    block038_ok,
    block039_ok,
    block040_ok,
    block041_ok,
    block042_ok]

private theorem same : boxes = GBStrip.records := by rfl

private theorem exact_list : (GBStrip.records.map entry).map key = targets := by
  decide +kernel

theorem exclude {a b : GaussianInt} {x y : ℕ}
    (mem : (13,x,y) ∈ targets)
    (hb : b.norm.natAbs < (radius (norm x y)+1)^2)
    (hc : 2 ≤ (gauss x y).norm.natAbs)
    (bc : IsCoprime b (gauss x y)) :
    a^3 + b^5 ≠ gauss x y ^ 13 := by
  have ok := all_ok
  rw [same] at ok
  exact excludeBatch (complete ok GBStrip.records_ok) (by rwa [exact_list]) hb hc bc

#print axioms exclude
end GBCrowdBits.Thirteen
