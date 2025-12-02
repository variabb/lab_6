// ============================================
// RSA Криптосистема - Повна реалізація
// ============================================

// Глобальні змінні для збереження ключів
let currentPublicKey = null;
let currentPrivateKey = null;
let currentN = null;
let currentPhi = null;

// ============================================
// МАТЕМАТИЧНІ УТИЛІТИ
// ============================================

/**
 * Найбільший спільний дільник (GCD) через алгоритм Евкліда
 */
function gcd(a, b) {
  a = BigInt(a);
  b = BigInt(b);
  while (b !== 0n) {
    [a, b] = [b, a % b];
  }
  return a;
}

/**
 * Розширений алгоритм Евкліда
 * Повертає {g, x, y} де g = gcd(a,b) і ax + by = g
 */
function extendedGcd(a, b) {
  a = BigInt(a);
  b = BigInt(b);

  if (a === 0n) {
    return { g: b, x: 0n, y: 1n };
  }

  let [oldR, r] = [a, b];
  let [oldS, s] = [1n, 0n];
  let [oldT, t] = [0n, 1n];

  while (r !== 0n) {
    const quotient = oldR / r;
    [oldR, r] = [r, oldR - quotient * r];
    [oldS, s] = [s, oldS - quotient * s];
    [oldT, t] = [t, oldT - quotient * t];
  }

  return { g: oldR, x: oldS, y: oldT };
}

/**
 * Обернене число за модулем (modular inverse)
 * d = e^(-1) mod phi
 */
function modInverse(e, phi) {
  e = BigInt(e);
  phi = BigInt(phi);

  const { g, x } = extendedGcd(e, phi);

  if (g !== 1n) {
    throw new Error("e та φ(N) не взаємно прості");
  }

  // Повертаємо позитивне значення
  let result = x % phi;
  if (result < 0n) {
    result += phi;
  }

  return result;
}

/**
 * Швидке піднесення до степеня за модулем (Binary Exponentiation)
 * base^exp mod mod
 */
function modPow(base, exp, mod) {
  base = BigInt(base);
  exp = BigInt(exp);
  mod = BigInt(mod);

  if (mod === 1n) return 0n;

  let result = 1n;
  base = base % mod;

  while (exp > 0n) {
    if (exp % 2n === 1n) {
      result = (result * base) % mod;
    }
    exp = exp >> 1n; // exp = exp / 2
    base = (base * base) % mod;
  }

  return result;
}

/**
 * Перевірка на простоту (простий тест для малих чисел)
 * Використовує пробне ділення
 */
function isPrime(n) {
  n = BigInt(n);

  if (n <= 1n) return false;
  if (n <= 3n) return true;
  if (n % 2n === 0n || n % 3n === 0n) return false;

  // Перевірка до sqrt(n)
  let i = 5n;
  while (i * i <= n) {
    if (n % i === 0n || n % (i + 2n) === 0n) {
      return false;
    }
    i += 6n;
  }

  return true;
}

/**
 * Автоматичний вибір відкритої експоненти e
 * Шукає перше просте число, взаємно просте з phi
 */
function findE(phi) {
  phi = BigInt(phi);

  // Стандартні значення e для RSA
  const commonE = [3n, 5n, 17n, 257n, 65537n];

  for (const e of commonE) {
    if (e < phi && gcd(e, phi) === 1n) {
      return e;
    }
  }

  // Якщо стандартні не підходять, шукаємо з 3
  let e = 3n;
  while (e < phi) {
    if (gcd(e, phi) === 1n) {
      return e;
    }
    e += 2n; // Тільки непарні
  }

  throw new Error("Не вдалося знайти відповідне e");
}

// ============================================
// ГЕНЕРАЦІЯ КЛЮЧІВ RSA
// ============================================

/**
 * Генерація ключів RSA
 */
function generateKeys(p, q, eOptional = null) {
  p = BigInt(p);
  q = BigInt(q);

  // Перевірка що p і q прості
  if (!isPrime(p)) {
    throw new Error("p не є простим числом");
  }
  if (!isPrime(q)) {
    throw new Error("q не є простим числом");
  }
  if (p === q) {
    throw new Error("p та q повинні бути різними");
  }

  // Обчислення N = p * q
  const N = p * q;

  // Обчислення φ(N) = (p-1)(q-1)
  const phi = (p - 1n) * (q - 1n);

  // Вибір або перевірка e
  let e;
  if (eOptional !== null && eOptional !== "") {
    e = BigInt(eOptional);
    if (e <= 1n || e >= phi) {
      throw new Error("e повинно бути в діапазоні 1 < e < φ(N)");
    }
    if (gcd(e, phi) !== 1n) {
      throw new Error("e та φ(N) повинні бути взаємно простими");
    }
  } else {
    e = findE(phi);
  }

  // Обчислення d = e^(-1) mod φ(N)
  const d = modInverse(e, phi);

  return {
    publicKey: { e: e.toString(), N: N.toString() },
    privateKey: { d: d.toString(), N: N.toString() },
    N: N.toString(),
    phi: phi.toString(),
  };
}

// ============================================
// ПЕРЕТВОРЕННЯ ТЕКСТ ↔ БАЙТИ ↔ БЛОКИ
// ============================================

/**
 * Текст → байти (UTF-8)
 */
function textToBytes(text) {
  const encoder = new TextEncoder();
  return encoder.encode(text);
}

/**
 * Байти → текст (UTF-8)
 */
function bytesToText(bytes) {
  const decoder = new TextDecoder("utf-8");
  return decoder.decode(bytes);
}

/**
 * Байти → блоки для RSA
 * Кожен блок має бути < N
 */
function bytesToBlocks(bytes, N) {
  N = BigInt(N);

  // Визначаємо максимальний розмір блоку
  // Беремо по 1 байту за раз, якщо N достатньо велике
  // Або кілька байтів, якщо N дуже велике
  const blocks = [];

  // Для безпеки беремо блоки по 1 байт (0-255)
  // Це гарантує що блок < N для будь-якого N > 255
  for (let i = 0; i < bytes.length; i++) {
    blocks.push(BigInt(bytes[i]));
  }

  return blocks;
}

/**
 * Блоки → байти
 */
function blocksToBytes(blocks) {
  const bytes = new Uint8Array(blocks.length);
  for (let i = 0; i < blocks.length; i++) {
    const block = BigInt(blocks[i]);
    if (block > 255n) {
      throw new Error(`Блок ${block} занадто великий для байта`);
    }
    bytes[i] = Number(block);
  }
  return bytes;
}

// ============================================
// ШИФРУВАННЯ ТА ДЕШИФРУВАННЯ
// ============================================

/**
 * Шифрування RSA
 */
function encryptRSA(publicKey, message) {
  const e = BigInt(publicKey.e);
  const N = BigInt(publicKey.N);

  // Перетворення тексту в байти
  const bytes = textToBytes(message);

  // Перетворення байтів у блоки
  const blocks = bytesToBlocks(bytes, N);

  // Шифрування кожного блоку: c = m^e mod N
  const cipherBlocks = blocks.map((m) => {
    if (m >= N) {
      throw new Error(`Блок ${m} >= N, неможливо зашифрувати`);
    }
    return modPow(m, e, N).toString();
  });

  return cipherBlocks;
}

/**
 * Дешифрування RSA
 */
function decryptRSA(privateKey, cipherBlocks) {
  const d = BigInt(privateKey.d);
  const N = BigInt(privateKey.N);

  // Дешифрування кожного блоку: m = c^d mod N
  const blocks = cipherBlocks.map((c) => {
    const cipher = BigInt(c);
    if (cipher >= N) {
      throw new Error(`Шифроблок ${cipher} >= N, неможливо розшифрувати`);
    }
    return modPow(cipher, d, N);
  });

  // Перетворення блоків у байти
  const bytes = blocksToBytes(blocks);

  // Перетворення байтів у текст
  const message = bytesToText(bytes);

  return message;
}

// ============================================
// UI ОБРОБНИКИ
// ============================================

/**
 * Показати повідомлення про помилку
 */
function showError(message) {
  const errorDiv = document.getElementById("errorMessage");
  errorDiv.textContent = message;
  errorDiv.style.display = "block";
  setTimeout(() => {
    errorDiv.style.display = "none";
  }, 5000);
}

/**
 * Очистити повідомлення про помилку
 */
function clearError() {
  document.getElementById("errorMessage").style.display = "none";
}

/**
 * Форматує об'єкт у JSON з відступами
 */
function formatJSON(obj) {
  return JSON.stringify(obj, null, 2);
}

/**
 * Обробник генерації ключів
 */
function handleGenerateKeys() {
  try {
    clearError();
    const p = document.getElementById("pInput").value.trim();
    const q = document.getElementById("qInput").value.trim();
    const eInput = document.getElementById("eInput").value.trim();

    if (!p || !q) {
      showError("Введіть обидва прості числа p та q");
      return;
    }

    const eOptional = eInput === "" ? null : eInput;
    const keys = generateKeys(p, q, eOptional);

    // Збереження ключів глобально
    currentPublicKey = keys.publicKey;
    currentPrivateKey = keys.privateKey;
    currentN = keys.N;
    currentPhi = keys.phi;

    // Відображення ключів у textarea
    document.getElementById("publicKeyDisplay").value = formatJSON({
      e: keys.publicKey.e,
      N: keys.publicKey.N,
    });

    document.getElementById("privateKeyDisplay").value = formatJSON({
      d: keys.privateKey.d,
      N: keys.privateKey.N,
    });

    // Очистити вивід
    document.getElementById("jsonOutput").value = "";
  } catch (error) {
    showError("Помилка генерації ключів: " + error.message);
  }
}

/**
 * Автоматичний вибір e
 */
function handleAutoE() {
  try {
    clearError();
    const p = document.getElementById("pInput").value.trim();
    const q = document.getElementById("qInput").value.trim();

    if (!p || !q) {
      showError("Спочатку введіть p та q");
      return;
    }

    const pBig = BigInt(p);
    const qBig = BigInt(q);

    if (!isPrime(pBig) || !isPrime(qBig)) {
      showError("p та q повинні бути простими числами");
      return;
    }

    const phi = (pBig - 1n) * (qBig - 1n);
    const e = findE(phi);

    document.getElementById("eInput").value = e.toString();
  } catch (error) {
    showError("Помилка вибору e: " + error.message);
  }
}

/**
 * Обробник шифрування
 */
function handleEncrypt() {
  try {
    clearError();

    if (!currentPublicKey || !currentPrivateKey) {
      showError("Спочатку згенеруйте ключі!");
      return;
    }

    const inputText = document.getElementById("jsonInput").value.trim();
    if (!inputText) {
      showError("Введіть JSON для шифрування");
      return;
    }

    let input;
    try {
      input = JSON.parse(inputText);
    } catch (e) {
      showError("Некоректний JSON: " + e.message);
      return;
    }

    if (!input.message || typeof input.message !== "string") {
      showError('JSON має містити поле "message"');
      return;
    }

    const cipherBlocks = encryptRSA(currentPublicKey, input.message);

    const result = {
      cipher: cipherBlocks,
      publicKey: {
        e: currentPublicKey.e,
        N: currentPublicKey.N,
      },
    };

    // Додати приватний ключ для демо (в реальності не передається)
    result.privateKey = {
      d: currentPrivateKey.d,
      N: currentPrivateKey.N,
    };

    document.getElementById("jsonOutput").value = formatJSON(result);
  } catch (error) {
    showError("Помилка шифрування: " + error.message);
  }
}

/**
 * Обробник дешифрування
 */
function handleDecrypt() {
  try {
    clearError();

    const inputText = document.getElementById("jsonInput").value.trim();
    if (!inputText) {
      showError("Введіть JSON для дешифрування");
      return;
    }

    let input;
    try {
      input = JSON.parse(inputText);
    } catch (e) {
      showError("Некоректний JSON: " + e.message);
      return;
    }

    if (!input.cipher || !Array.isArray(input.cipher)) {
      showError('JSON має містити масив "cipher"');
      return;
    }

    if (input.cipher.length === 0) {
      showError("cipher порожній");
      return;
    }

    // Використати приватний ключ з JSON або поточний
    let privateKey = input.privateKey || currentPrivateKey;

    if (!privateKey) {
      showError(
        "Приватний ключ не знайдено. Передайте його в JSON або згенеруйте ключі."
      );
      return;
    }

    // Перевірити коректність приватного ключа
    if (!privateKey.d || !privateKey.N) {
      showError("Приватний ключ некоректний");
      return;
    }

    const message = decryptRSA(privateKey, input.cipher);

    const result = {
      message: message,
    };

    document.getElementById("jsonOutput").value = formatJSON(result);
  } catch (error) {
    showError("Помилка дешифрування: " + error.message);
  }
}

// ============================================
// ІНІЦІАЛІЗАЦІЯ
// ============================================

document.addEventListener("DOMContentLoaded", function () {
  // Прив'язка обробників подій
  document
    .getElementById("generateKeysButton")
    .addEventListener("click", handleGenerateKeys);
  document.getElementById("autoEButton").addEventListener("click", handleAutoE);
  document
    .getElementById("encryptButton")
    .addEventListener("click", handleEncrypt);
  document
    .getElementById("decryptButton")
    .addEventListener("click", handleDecrypt);

  console.log("RSA Криптосистема завантажена");
});
