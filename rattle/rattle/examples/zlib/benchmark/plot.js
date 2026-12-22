// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Draws report.js's results.
import fs from "fs";

const COLORS = {
  "rattle-assembly": "#7a0177",
  "rattle-faster": "#d55e00",
  "rattle-lean-zip": "#e69f00",
  "lean-zip-pgo": "#0072b2",
  "lean-zip": "#00a0c6",
  // These aren't formally verified, so they are pale.
  "libdeflate": "#b3e2d5",
  "isa-l": "#b8b8b8",
  "zlib-ng": "#cacaff",
  "zlib-rs": "#ddcbb6",
  "miniz_oxide": "#e8df9c",
  "zlib": "#f0d7e5",
};
const [MIDDLE, END] = ['text-anchor="middle"', 'text-anchor="end"'];

const text = (x, y, words, more = "") => `<text x="${x}" y="${y}" ${more}>${words}</text>\n`;
const dot = (x, y, radius, color) => `<circle cx="${x}" cy="${y}" r="${radius}" fill="${color}"/>\n`;
const stroke = (points, width, color) =>
  `<polyline points="${points.join(" ")}" stroke-width="${width}" stroke="${color}" fill="none"/>\n`;

function write(path, title, subtitle, picture) {
  const frame = 'xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 580" font-family="sans-serif" font-size="13"';
  const pale = text(750, 547, "Pale: implementation is") + text(750, 565, "not formally verified.");
  const titles = text(70, 24, title, 'font-size="18"') + text(70, 44, subtitle) + pale;
  fs.writeFileSync(path, `<svg ${frame}>\n<rect width="900" height="580" fill="white"/>\n${titles}${picture}</svg>\n`);
}

export function plotCompression(path, subtitle, encoders) {
  const [ratios, speeds] = [encoders.map(it => it.ratio), encoders.map(it => it.speed)];
  const [left, right] = [Math.floor(Math.min(...ratios)), Math.ceil(Math.max(...ratios))];
  const [bottom, top] = [Math.min(...speeds) / 1.3, Math.max(...speeds) * 1.3];
  const x = ratio => (70 + (660 * (ratio - left)) / (right - left)).toFixed(1);
  const y = speed => (520 - (455 * Math.log(speed / bottom)) / Math.log(top / bottom)).toFixed(1);

  let picture = text(400, 565, "Compressed size, % of the original", MIDDLE);
  picture += text(-290, 20, "MiB/s, logarithmic", MIDDLE + ' transform="rotate(-90)"');
  picture += text(750, 500, "Large dots are level 6.") + text(750, 520, "Curves interpolate.");
  for (let ratio = left; ratio <= right; ratio++) picture += text(x(ratio), 540, ratio, MIDDLE);
  for (const speed of [1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000]) {
    if (speed < bottom || speed > top) continue;
    picture += stroke([70, y(speed), 730, y(speed)], 1, "#ddd") + text(62, y(speed), speed, END + ' dy="4"');
  }

  picture += stroke([108, 104, 80, 76, 80, 88, 80, 76, 92, 76], 2, "black") + text(102, 86, "Up and to the left is best");

  // The verified codecs come first, and are drawn last.
  let [before, legend] = [{}, 334];
  for (const it of encoders.toReversed()) {
    const color = COLORS[it.codec];
    picture += dot(x(it.ratio), y(it.speed), it.level == 6 ? 5.5 : 3, color);
    if (it.codec != before.codec) {
      legend -= 22;
      picture += dot(755, legend - 4, 4, color) + text(766, legend, it.codec);
    } else {
      // Size and time, not speed, change evenly between two levels, as if the data were split between them.
      const curve = [];
      for (let part = 0; part <= 1; part += 1 / 16) {
        curve.push(x((1 - part) * before.ratio + part * it.ratio), y(1 / ((1 - part) / before.speed + part / it.speed)));
      }
      picture += stroke(curve, 1.5, color);
    }
    before = it;
  }
  write(path, "Compression", subtitle, picture);
}

export function plotDecompression(path, subtitle, decoders) {
  const fastestFirst = decoders.toSorted((a, b) => b.speed - a.speed);
  let picture = text(450, 565, "MiB/s of output, with the slowest and fastest repeat (right is better)", MIDDLE);
  let y = 40;
  for (const it of fastestFirst) {
    const x = 150 + (600 * it.speed) / fastestFirst[0].speed;
    y += 42;
    const isVerified = /^(rattle|lean-zip)/.test(it.codec);
    const [bar, label] = isVerified ? [COLORS[it.codec], 'fill="black"'] : ["#ddd", 'fill="#888"'];
    picture += stroke([150, y, x, y], 28, bar);
    picture += text(140, y + 5, it.codec, `${END} ${label}`) + text(x + 8, y + 5, it.range, label);
  }
  write(path, "Decompression", subtitle, picture);
}
