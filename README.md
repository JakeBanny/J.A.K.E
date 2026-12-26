# J.A.K.E

Gemini ile çalışan, Türkçe konuşan masaüstü sesli asistan. Windows için geliştirilmiştir.

## Özellikler

- **Sesli kullanım:** canlı konuşma ve “Hey Jake” ile uyandırma
- **Bilgisayar kontrolü:** uygulama açma/kapatma, pencere, klavye, fare, ses, parlaklık, güç işlemleri, komut çalıştırma
- **Ekran:** ekranı okuma ve analiz etme, ekranda tıklama, çok adımlı işler, arka planda izleme
- **Harita ve bilgi:** 3B dünya/harita, haberler, döviz ve altın, hava durumu, depremler, canlı kameralar
- **İletişim:** e-posta okuma, WhatsApp ve Telegram mesajı, telefon araması, telefonumu bul
- **Günlük işler:** alarm, dosya oluşturma ve inceleme, kalıcı hafıza
- **Telefondan erişim:** yerel ağ üzerinden, eşleştirme koduyla

## Gereksinimler

- Windows 10/11
- Python 3.12
- [Gemini API anahtarı](https://aistudio.google.com/apikey)
- Mikrofon ve internet bağlantısı

## Kurulum

```bash
git clone https://github.com/KULLANICI_ADIN/jake.git
cd jake
python -m venv .venv
.venv\Scripts\activate
pip install -r requirements.txt
pythonw J_A_K_E.pyw
```

`J_A_K_E.pyw` dosyasına çift tıklamak da yeterlidir; eksik kütüphaneler ilk açılışta kurulur.

Tarayıcı gerektiren özellikler hata verirse: `playwright install chromium`

İlk açılışta API anahtarını girin. İsterseniz `GEMINI_API_KEY` ortam değişkenini de kullanabilirsiniz.

## Güvenlik ve gizlilik

Kullanmadan önce okuyun. Bu uygulama bilgisayarınızda geniş yetkiyle çalışır.

- Varsayılan onay ayarında (`kritik`) yalnızca silme ve biçimlendirme gibi işlemler için onay istenir. Kapatma, komut çalıştırma, tıklama gibi diğer işlemler **sormadan** yapılabilir. Her riskli işte onay için `config.json` içinde `"onay": "hepsi"` yapın.
- Ses, ekran görüntüsü, dosya ve mail içerikleri, kullandığınız özelliğe göre Google Gemini’ye gönderilebilir.
- Ayarlar `~/.jake/config.json` dosyasında tutulur. “Hatırla” seçilirse API anahtarı burada **düz metin** olarak saklanır. Mail şifresi Windows DPAPI ile şifrelenir.
- Telefon erişimi açılırsa 8765 (TCP), 8766 ve 8767 (UDP) portları kullanılır, güvenlik duvarı kuralı eklenir ve Windows başlangıcına bir bekçi kaydı yazılır. Bu özelliği yalnızca güvendiğiniz ağlarda açın.

## Not

Harita, haber ve piyasa verileri üçüncü taraf servislerden alınır. Her servisin kendi kullanım koşulları geçerlidir.

## İletişim

[E-posta](mailto:jakebanny31@gmail.com) · [Instagram](https://www.instagram.com/jakebanny0/)

