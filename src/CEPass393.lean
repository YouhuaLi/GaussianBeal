import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem393 : ℕ := 0x8038038060181808089df642
namespace File393
private theorem p0 : Smaller rem393 1 → Span 556072 556572 := batch rem393 1 556072 556572 0x0 (by decide +kernel)
private theorem p1 : Smaller rem393 1 → Span 556572 557072 := batch rem393 1 556572 557072 0x0 (by decide +kernel)
private theorem p2 : Smaller rem393 1 → Span 557072 557572 := batch rem393 1 557072 557572 0x0 (by decide +kernel)
private theorem p3 : Smaller rem393 1 → Span 557572 558072 := batch rem393 1 557572 558072 0x0 (by decide +kernel)
private theorem p4 : Smaller rem393 1 → Span 558072 558572 := batch rem393 1 558072 558572 0x0 (by decide +kernel)
private theorem p5 : Smaller rem393 1 → Span 558572 559072 := batch rem393 1 558572 559072 0x0 (by decide +kernel)
private theorem p6 : Smaller rem393 1 → Span 559072 559572 := batch rem393 1 559072 559572 0x0 (by decide +kernel)
private theorem p7 : Smaller rem393 1 → Span 559572 560072 := batch rem393 1 559572 560072 0x0 (by decide +kernel)
private theorem p8 : Smaller rem393 1 → Span 560072 560572 := batch rem393 1 560072 560572 0x0 (by decide +kernel)
private theorem p9 : Smaller rem393 1 → Span 560572 561072 := batch rem393 1 560572 561072 0x0 (by decide +kernel)
private theorem p10 : Smaller rem393 1 → Span 561072 561572 := batch rem393 1 561072 561572 0x0 (by decide +kernel)
private theorem p11 : Smaller rem393 1 → Span 561572 562072 := batch rem393 1 561572 562072 0x0 (by decide +kernel)
private theorem p12 : Smaller rem393 1 → Span 562072 562572 := batch rem393 1 562072 562572 0x0 (by decide +kernel)
private theorem p13 : Smaller rem393 1 → Span 562572 563072 := batch rem393 1 562572 563072 0x0 (by decide +kernel)
private theorem p14 : Smaller rem393 1 → Span 563072 563408 := batch rem393 1 563072 563408 0x3acf2eb3ea968aca64bce0ac64ebcdb2ef58b190a00d9a4759e481e2fd3074457204d7094132e0c1bde554d75a53d54d64038fc944d58fd80135f9b071bde141b8468d5c001046d4e885fb3d80c0d8e1d7f7c936fe92408738a57409717d59d05611857c350055b42f8c5c18a87f7b247d508525b1f642b207fe022010eeaf6394ff3e2960133244150915813d2c22d79ad298ab70aef58b9c5aa9b6b3a12dee2ab72ac646ae822ef62b8bf2ca70b6b52b5e880a1005146d6133b2541df7bb794a7df1051a48759f5ad69006adc89fc808809f86bf34a3fd485d8043f710c921c1fec4998001a22981e38079c34fdfc38a0329714023da900213fae2500fe93a51fb1dfac08c9c885175c81ff7fcd6e75b5b156e05c5f5694955b95611a400f9e0eeaa70762d3a045e6dc04f18f7e7d97835ae2ef60b4a927e60537c3d006dc633cc1bcf37898450accfefd00a025fe78be28bbd4ad290bbd62f37abacfadacaae832801fe3ad656b5353299a926f7455b8973955ad7d47ddee3003dc64d298ac752e72ab9caa900bfe64929672d6a6b3a12dedead7e2ce7ebbd5a (by decide +kernel)
theorem finish : Smaller rem393 1 → Span 556072 563408 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File393
end FourthEleven.Code
